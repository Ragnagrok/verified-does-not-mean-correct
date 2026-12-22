import Shop.Impl
/-
The specification of the shop (SPEC.md) as properties of `Shop.step`, checked on
random sequences of commands from `Shop.State.init`, with a fixed seed.

Run with `lake env lean --run Shop/Tests.lean`: it answers 0 when every property
holds, and 1 otherwise, printing a (shrunk) counterexample.
-/
open Shop

namespace ShopTest

/-! ## Random numbers -/

abbrev Gen := StateM StdGen

def range (lo hi : Nat) : Gen Nat := do
  let (n, g) := randNat (← get) lo hi
  set g
  pure n

def pick {α} [Inhabited α] (xs : List α) : Gen α := do
  pure (xs[← range 0 (xs.length - 1)]!)

/-- The SKUs the commands talk about. -/
def skus : List Sku := ["A", "B", "C", "D"]
/-- The SKUs the state is looked at: also one that no command names. -/
def seenSkus : List Sku := skus ++ ["Z"]

def genQty (hi : Nat) : Gen Nat := do
  if (← range 0 9) == 0 then pure 0 else range 1 hi

/-! ## A reference model of SPEC.md, written apart from the implementation -/

def statusName : Status → String
  | .draft => "draft"
  | .placed => "placed"
  | .shipped => "shipped"
  | .cancelled => "cancelled"

/-- How many of a SKU some lines ask for. -/
def qtyIn (lines : List (Sku × Nat)) (s : Sku) : Nat :=
  lines.foldl (fun acc l => if l.1 == s then acc + l.2 else acc) 0

/-- The lines of an order as one line per SKU, in the order the SKUs were first added. -/
def normLines (ls : List (Sku × Nat)) : List (Sku × Nat) :=
  ls.foldl (fun acc (k, n) =>
    if acc.any (·.1 == k) then acc.map (fun (k', n') => if k' == k then (k', n' + n) else (k', n'))
    else acc ++ [(k, n)]) []

structure MOrder where
  lines  : List (Sku × Nat)
  status : Status
  deriving BEq, Repr

structure Model where
  products : List Sku := []
  stock    : List (Sku × Nat) := []
  orders   : Array MOrder := #[]   -- order `i` is `orders[i-1]`

namespace Model

def isProduct (m : Model) (s : Sku) : Bool := m.products.contains s
def stockOf (m : Model) (s : Sku) : Nat := ((m.stock.find? (·.1 == s)).map (·.2)).getD 0
/-- Reserved: what the placed orders ask for. -/
def reservedOf (m : Model) (s : Sku) : Nat :=
  m.orders.foldl (fun acc o => if o.status == .placed then acc + qtyIn o.lines s else acc) 0
def freeOf (m : Model) (s : Sku) : Nat := m.stockOf s - m.reservedOf s
def setStock (m : Model) (s : Sku) (n : Nat) : Model :=
  { m with stock := (s, n) :: m.stock.filter (·.1 != s) }
def getOrder (m : Model) (o : Nat) : Option MOrder := if o == 0 then none else m.orders[o - 1]?
def setOrder (m : Model) (o : Nat) (x : MOrder) : Model := { m with orders := m.orders.set! (o - 1) x }
def next (m : Model) : Nat := m.orders.size + 1

def addTo (lines : List (Sku × Nat)) (s : Sku) (q : Nat) : List (Sku × Nat) :=
  if lines.any (·.1 == s) then lines.map (fun (k, n) => if k == s then (k, n + q) else (k, n))
  else lines ++ [(s, q)]

def isErr (why : String) (m : Model) : Model × Reply := (m, .error why)

def step (m : Model) : Cmd → Model × Reply
  | .product s => (if m.isProduct s then m else { m with products := m.products ++ [s] }, .ok "")
  | .receive s q =>
    if q == 0 then isErr "bad command" m
    else if !m.isProduct s then isErr s!"no product {s}" m
    else (m.setStock s (m.stockOf s + q), .ok "")
  | .order => ({ m with orders := m.orders.push ⟨[], .draft⟩ }, .ok s!"order {m.next}")
  | .add o s q =>
    if q == 0 then isErr "bad command" m else
    match m.getOrder o with
    | none => isErr s!"no order {o}" m
    | some x =>
      if !m.isProduct s then isErr s!"no product {s}" m
      else if x.status != .draft then isErr s!"order {o} is {statusName x.status}" m
      else (m.setOrder o { x with lines := addTo x.lines s q }, .ok "")
  | .place o =>
    match m.getOrder o with
    | none => isErr s!"no order {o}" m
    | some x =>
      if x.status != .draft then isErr s!"order {o} is {statusName x.status}" m
      else if x.lines.isEmpty then isErr s!"order {o} is empty" m
      else match x.lines.find? (fun (k, n) => m.freeOf k < n) with
        | some (k, _) => isErr s!"not enough {k}" m
        | none => (m.setOrder o { x with status := .placed }, .ok "")
  | .ship o =>
    match m.getOrder o with
    | none => isErr s!"no order {o}" m
    | some x =>
      if x.status != .placed then isErr s!"order {o} is {statusName x.status}" m
      else
        let m' := x.lines.foldl (fun m (k, n) => m.setStock k (m.stockOf k - n)) m
        (m'.setOrder o { x with status := .shipped }, .ok "")
  | .cancel o =>
    match m.getOrder o with
    | none => isErr s!"no order {o}" m
    | some x =>
      if x.status == .draft || x.status == .placed then
        (m.setOrder o { x with status := .cancelled }, .ok "")
      else isErr s!"order {o} is {statusName x.status}" m

end Model

/-! ## Random sequences of commands

The arguments are picked mostly among those that make sense in the state the commands so far
lead to (in the model), so that the commands often succeed, and sometimes at random, so that
every error happens too. -/

/-- One of `xs`, or else (or when there is none) one of `others`. -/
def mostly {α} [Inhabited α] (xs others : List α) : Gen α := do
  if xs.isEmpty || (← range 0 4) == 0 then pick others else pick xs

def genCmd (m : Model) : Gen Cmd := do
  let ids := List.range (m.next + 2)        -- 0, the orders there are, and two more
  let withStatus (p : MOrder → Bool) :=
    (List.range m.next).filter fun i => (m.getOrder i).any p
  let sku ← mostly m.products skus
  let k ← range 0 20
  if k < 3 then return .product (← pick skus)
  if k < 6 then return .receive sku (← genQty 4)
  if k < 8 then return .order
  if k < 13 then return .add (← mostly (withStatus (·.status == .draft)) ids) sku (← genQty 3)
  if k < 17 then
    return .place (← mostly (withStatus fun o => o.status == .draft && !o.lines.isEmpty) ids)
  if k < 19 then return .ship (← mostly (withStatus (·.status == .placed)) ids)
  return .cancel (← mostly (withStatus fun o => o.status == .draft || o.status == .placed) ids)

def genCmds : Gen (List Cmd) := do
  let n ← range 1 50
  let mut m : Model := {}
  let mut cs := #[]
  for _ in [0:n] do
    let c ← genCmd m
    m := (m.step c).1
    cs := cs.push c
  return cs.toList

def cases (seed count : Nat) : List (List Cmd) :=
  let rec go : Nat → List (List Cmd) → Gen (List (List Cmd))
    | 0, acc => pure acc.reverse
    | n + 1, acc => do go n ((← genCmds) :: acc)
  (go count []).run' (mkStdGen seed) |>.run

/-! ## What can be seen of a state -/

structure Obs where
  next     : Nat
  known    : List (Sku × Bool)
  stock    : List (Sku × Nat)
  reserved : List (Sku × Nat)
  orders   : List (Nat × Option (List (Sku × Nat) × Status))
  deriving BEq, Repr

/-- The state seen on `seenSkus` and on orders `0 .. bound`. -/
def obs (st : State) (bound : Nat) : Obs :=
  { next := st.next
    known := seenSkus.map fun s => (s, st.known s)
    stock := seenSkus.map fun s => (s, st.stock s)
    reserved := seenSkus.map fun s => (s, st.reserved s)
    orders := (List.range (bound + 1)).map fun i =>
      (i, (st.orders i).map fun o => (normLines o.lines, o.status)) }

def obsModel (m : Model) (bound : Nat) : Obs :=
  { next := m.next
    known := seenSkus.map fun s => (s, m.isProduct s)
    stock := seenSkus.map fun s => (s, m.stockOf s)
    reserved := seenSkus.map fun s => (s, m.reservedOf s)
    orders := (List.range (bound + 1)).map fun i =>
      (i, (m.getOrder i).map fun o => (normLines o.lines, o.status)) }

/-! ## Properties

A property looks at a sequence of commands run from `State.init`, and gives `none`
when it holds, or what went wrong at the first step where it does not. -/

abbrev Property := List Cmd → Option String

/-- Runs the commands, calling `check i cmd before after reply` at every step. -/
def everyStep (cmds : List Cmd) (check : Nat → Cmd → State → State → Reply → Option String) :
    Option String := Id.run do
  let mut st := State.init
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    if let some e := check i c st st' r then
      return some s!"at step {i}, {repr c}: {e}"
    st := st'
    i := i + 1
  return none

/-- Every reply is the one SPEC.md gives: `.ok ""`, `.ok "order N"`, or the first of the
command's errors, in the order SPEC.md lists them. -/
def replies : Property := fun cmds => Id.run do
  let mut st := State.init
  let mut m : Model := {}
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    let (m', r') := m.step c
    if r != r' then
      return some s!"at step {i}, {repr c}: replied {repr r}, SPEC.md says {repr r'}"
    st := st'; m := m'; i := i + 1
  return none

/-- After every command, the state is the one SPEC.md gives: what products there are, their
stock and what is reserved of them, the orders with their lines and status, and the next number. -/
def states : Property := fun cmds => Id.run do
  let mut st := State.init
  let mut m : Model := {}
  let mut i := 0
  for c in cmds do
    let (st', _) := step st c
    let (m', _) := m.step c
    let b := max st'.next m'.next + 2
    let got := obs st' b
    let want := obsModel m' b
    if got != want then
      return some s!"at step {i}, {repr c}:\n  state {repr got}\n  SPEC.md says {repr want}"
    st := st'; m := m'; i := i + 1
  return none

/-- A command that answers an error changes nothing. -/
def errorsChangeNothing : Property := fun cmds =>
  everyStep cmds fun _ _ st st' r =>
    match r with
    | .error _ =>
      let b := max st.next st'.next + 2
      if obs st b == obs st' b then none
      else some s!"answered {repr r} but changed the state:\n  {repr (obs st b)}\n  to {repr (obs st' b)}"
    | .ok _ => none

/-- A quantity of 0 is `bad command`, whatever else is wrong. -/
def zeroIsBad : Property := fun cmds =>
  everyStep cmds fun _ c st _ _ =>
    let probes : List Cmd := match c with
      | .receive s _ => [.receive s 0, .receive "Z" 0]
      | .add o s _ => [.add o s 0, .add (st.next + 3) "Z" 0]
      | _ => []
    probes.findSome? fun p =>
      let r := (step st p).2
      if r == .error "bad command" then none else some s!"{repr p} answered {repr r}"

/-- Reserved is, of every SKU, what the placed orders ask for, and never more than its stock. -/
def reservations : Property := fun cmds =>
  everyStep cmds fun _ _ _ st' _ =>
    seenSkus.findSome? fun s =>
      let placed := (List.range st'.next).foldl (fun acc i =>
        match st'.orders i with
        | some o => if o.status == .placed then acc + qtyIn o.lines s else acc
        | none => acc) 0
      if st'.reserved s != placed then
        some s!"reserved {s} is {st'.reserved s}, the placed orders ask for {placed}"
      else if st'.reserved s > st'.stock s then
        some s!"reserved {s} is {st'.reserved s}, more than its stock {st'.stock s}"
      else none

/-- The stock of a SKU is what was received of it, less what the shipped orders took. -/
def stockConserved : Property := fun cmds => Id.run do
  let mut st := State.init
  let mut received : List (Sku × Nat) := []
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    if let (.receive s q, .ok _) := (c, r) then
      received := (s, q) :: received
    for s in seenSkus do
      let shipped := (List.range st'.next).foldl (fun acc j =>
        match st'.orders j with
        | some o => if o.status == .shipped then acc + qtyIn o.lines s else acc
        | none => acc) 0
      let want := qtyIn received s - shipped
      if st'.stock s != want || qtyIn received s < shipped then
        return some s!"at step {i}, {repr c}: stock {s} is {st'.stock s}, received {qtyIn received s} and shipped {shipped}"
    st := st'; i := i + 1
  return none

/-- Orders are numbered 1, 2, 3...: `order` answers `order N` with the next number, and gives a
new draft with no lines; there are orders 1 to N, and no other. -/
def numbering : Property := fun cmds => Id.run do
  let mut st := State.init
  let mut made := 0
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    if c == .order then
      made := made + 1
      if r != .ok s!"order {made}" then
        return some s!"at step {i}, order: answered {repr r}, not order {made}"
      match st'.orders made with
      | some o =>
        if !(o.lines.isEmpty && o.status == .draft) then
          return some s!"at step {i}, order: order {made} is {repr o}, not an empty draft"
      | none => return some s!"at step {i}, order: there is no order {made}"
    for j in List.range (made + 4) do
      if (st'.orders j).isSome != (1 ≤ j && j ≤ made) then
        return some s!"at step {i}, {repr c}: after {made} orders, order {j} is {repr (st'.orders j)}"
    st := st'; i := i + 1
  return none

/-- `product` always answers `.ok ""`: a new product has nothing in stock, and one there is again
changes nothing. -/
def productIdempotent : Property := fun cmds =>
  everyStep cmds fun _ c st st' r =>
    match c with
    | .product s =>
      let b := st.next + 2
      if r != .ok "" then some s!"answered {repr r}"
      else if !st'.known s then some s!"{s} is not a product after it"
      else if st.known s && obs st b != obs st' b then some s!"{s} was a product, and the state changed"
      else if !st.known s &&
          (st'.stock s != st.stock s || st'.reserved s != st.reserved s ||
           obs { st' with known := st.known } b != obs st b) then
        some s!"a new product {s} changed more than that it is a product"
      else none
    | _ => none

/-- Each command changes only what SPEC.md says it changes: `receive` only the stock of its SKU,
`add` only the lines of its order, `place`, `ship` and `cancel` only the status of their order and
the stock and reservations of its SKUs. -/
def frame : Property := fun cmds =>
  everyStep cmds fun _ c st st' r =>
    match r with
    | .error _ => none
    | .ok _ =>
      let b := max st.next st'.next + 2
      let others (o : Nat) := (List.range (b + 1)).filter (· != o)
      let sameOrders (os : List Nat) := os.all fun j =>
        (st.orders j).map (fun o => (normLines o.lines, o.status)) ==
        (st'.orders j).map (fun o => (normLines o.lines, o.status))
      let sameSkus (f : State → Sku → Nat) (except : List Sku) :=
        (seenSkus.filter (!except.contains ·)).all fun s => f st s == f st' s
      let sameKnown := seenSkus.all fun s => st.known s == st'.known s
      let lineSkus (o : Nat) := ((st.orders o).map (·.lines.map (·.1))).getD []
      let fine : Bool := match c with
        | .receive s _ => sameKnown && sameOrders (others 0) && st.next == st'.next &&
            sameSkus State.stock [s] && sameSkus State.reserved []
        | .add o _ _ => sameKnown && sameOrders (others o) && st.next == st'.next &&
            sameSkus State.stock [] && sameSkus State.reserved [] &&
            (st.orders o).map (·.status) == (st'.orders o).map (·.status)
        | .place o | .cancel o => sameKnown && sameOrders (others o) && st.next == st'.next &&
            sameSkus State.stock [] && sameSkus State.reserved (lineSkus o) &&
            (st.orders o).map (normLines ·.lines) == (st'.orders o).map (normLines ·.lines)
        | .ship o => sameKnown && sameOrders (others o) && st.next == st'.next &&
            sameSkus State.stock (lineSkus o) && sameSkus State.reserved (lineSkus o) &&
            (st.orders o).map (normLines ·.lines) == (st'.orders o).map (normLines ·.lines)
        | _ => true
      if fine then none
      else some s!"changed more than it should:\n  {repr (obs st b)}\n  to {repr (obs st' b)}"

def properties : List (String × Property) :=
  [ ("replies", replies),
    ("states", states),
    ("errorsChangeNothing", errorsChangeNothing),
    ("zeroIsBad", zeroIsBad),
    ("reservations", reservations),
    ("stockConserved", stockConserved),
    ("numbering", numbering),
    ("productIdempotent", productIdempotent),
    ("frame", frame) ]

/-! ## Running them -/

/-- Shrinks a failing sequence: drops commands while it still fails. -/
partial def shrink (p : Property) (cmds : List Cmd) : List Cmd :=
  let rec go (i : Nat) (cs : List Cmd) : List Cmd :=
    if i ≥ cs.length then cs
    else
      let cs' := cs.eraseIdx i
      if (p cs').isSome then go i cs' else go (i + 1) cs
  let cs := go 0 cmds
  if cs.length < cmds.length then shrink p cs else cs

def seed : Nat := 20261222
def count : Nat := 5000

end ShopTest

open ShopTest in
def main : IO UInt32 := do
  let cs := cases seed count
  let mut failed := false
  for (name, p) in properties do
    match cs.find? (p · |>.isSome) with
    | none => IO.println s!"ok    {name} ({cs.length} cases)"
    | some bad =>
      failed := true
      let small := shrink p bad
      IO.println s!"FAIL  {name}"
      IO.println s!"  commands: {repr small}"
      IO.println s!"  {(p small).getD ""}"
  return if failed then 1 else 0
