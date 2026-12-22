import Shop.Impl
/-
The specification of SPEC.md as properties of `Shop.step` and `Shop.run`, checked on random
sequences of commands from `State.init`, with a fixed seed.

`Spec` below is SPEC.md written down a second time, as plainly as it reads and with nothing of
`Shop/Impl.lean`: products are a list, stock is a list of SKUs and quantities, orders are a list
in the order they were made, and what is reserved is not kept but worked out from the placed orders.
-/
open Shop

namespace Spec

structure M where
  products : List Sku               -- the products there are
  stock    : List (Sku × Nat)       -- what there is of each (missing = 0)
  orders   : List Order             -- order i is the i-th of the list (1, 2, 3...)

def M.init : M := ⟨[], [], []⟩

def M.known (m : M) (s : Sku) : Bool := m.products.contains s

def M.stockOf (m : M) (s : Sku) : Nat :=
  match m.stock.find? (·.1 == s) with
  | some (_, q) => q
  | none => 0

def M.setStock (m : M) (s : Sku) (q : Nat) : M :=
  { m with stock := (s, q) :: m.stock.filter (·.1 != s) }

/-- How many of a SKU an order's lines have. -/
def qtyIn (lines : List (Sku × Nat)) (s : Sku) : Nat :=
  (lines.filter (·.1 == s)).foldl (· + ·.2) 0

/-- Reserved: what the placed orders have. -/
def M.reservedOf (m : M) (s : Sku) : Nat :=
  (m.orders.filter (·.status == .placed)).foldl (fun acc o => acc + qtyIn o.lines s) 0

def M.free (m : M) (s : Sku) : Nat := m.stockOf s - m.reservedOf s

def M.order? (m : M) (o : Nat) : Option Order :=
  if o = 0 then none else m.orders[o - 1]?

def M.setOrder (m : M) (o : Nat) (ord : Order) : M :=
  { m with orders := m.orders.set (o - 1) ord }

def bad : Reply := .error "bad command"

def step (m : M) : Cmd → M × Reply
  | .product s =>
    ({ m with products := if m.known s then m.products else m.products ++ [s] }, .ok "")
  | .receive s q =>
    if q = 0 then (m, bad)
    else if !m.known s then (m, .error s!"no product {s}")
    else (m.setStock s (m.stockOf s + q), .ok "")
  | .order =>
    ({ m with orders := m.orders ++ [⟨[], .draft⟩] }, .ok s!"order {m.orders.length + 1}")
  | .add o s q =>
    if q = 0 then (m, bad) else
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if !m.known s then (m, .error s!"no product {s}")
      else if ord.status != .draft then (m, .error s!"order {o} is {ord.status.name}")
      else
        let lines :=
          if ord.lines.any (·.1 == s) then ord.lines.map (fun (k, n) => if k == s then (k, n + q) else (k, n))
          else ord.lines ++ [(s, q)]
        (m.setOrder o { ord with lines }, .ok "")
  | .place o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status != .draft then (m, .error s!"order {o} is {ord.status.name}")
      else if ord.lines.isEmpty then (m, .error s!"order {o} is empty")
      else match ord.lines.find? (fun (k, n) => m.free k < n) with
        | some (k, _) => (m, .error s!"not enough {k}")
        | none => (m.setOrder o { ord with status := .placed }, .ok "")
  | .ship o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status != .placed then (m, .error s!"order {o} is {ord.status.name}")
      else
        let m' := ord.lines.foldl (fun m (k, n) => m.setStock k (m.stockOf k - n)) m
        (m'.setOrder o { ord with status := .shipped }, .ok "")
  | .cancel o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status == .draft || ord.status == .placed then
        (m.setOrder o { ord with status := .cancelled }, .ok "")
      else (m, .error s!"order {o} is {ord.status.name}")

end Spec

/-! ## What can be seen of a state -/

/-- The SKUs the generator uses, and one it never uses. -/
def skus : List Sku := ["A", "B", "C", "D"]
def seen : List Sku := skus ++ ["E", ""]

structure Obs where
  known    : List (Sku × Bool)
  stock    : List (Sku × Nat)
  reserved : List (Sku × Nat)
  orders   : List (Nat × Option Order)
  deriving DecidableEq, Repr

def obsImpl (st : State) (bound : Nat) : Obs :=
  ⟨seen.map (fun k => (k, st.known k)), seen.map (fun k => (k, st.stock k)),
   seen.map (fun k => (k, st.reserved k)), (List.range bound).map (fun i => (i, st.orders i))⟩

def obsSpec (m : Spec.M) (bound : Nat) : Obs :=
  ⟨seen.map (fun k => (k, m.known k)), seen.map (fun k => (k, m.stockOf k)),
   seen.map (fun k => (k, m.reservedOf k)), (List.range bound).map (fun i => (i, m.order? i))⟩

/-- How far to look at the orders after `cmds`: past every order there can be. -/
def boundFor (cmds : List Cmd) : Nat := cmds.length + 3

def isError : Reply → Bool
  | .error _ => true
  | .ok _ => false

/-! ## The properties

Each takes a sequence of commands, run from `State.init`, and gives `none` when it holds, or what
went wrong. -/

abbrev Prop' := List Cmd → Option String

def showCmd (c : Cmd) : String := reprStr c
def showReply (r : Reply) : String := reprStr r

/-- Walks the commands with the implementation and the spec side by side. -/
def walk (cmds : List Cmd)
    (check : Nat → Cmd → State → Spec.M → State × Reply → Spec.M × Reply → Option String) :
    Option String := Id.run do
  let mut st := State.init
  let mut m := Spec.M.init
  let mut i := 0
  for c in cmds do
    let r := step st c
    let r' := Spec.step m c
    if let some e := check i c st m r r' then
      return some s!"at command {i}, {showCmd c}: {e}"
    st := r.1
    m := r'.1
    i := i + 1
  return none

/-- 1. Every command answers what SPEC.md says, errors included, in their order. -/
def propReplies : Prop' := fun cmds =>
  walk cmds fun _ _ _ _ (_, r) (_, r') =>
    if r == r' then none else some s!"replied {showReply r}, SPEC.md says {showReply r'}"

/-- 2. After every command, the products, stock, reservations and orders are what SPEC.md says. -/
def propState : Prop' := fun cmds =>
  let b := boundFor cmds
  walk cmds fun _ _ _ _ (st, _) (m, _) =>
    let a := obsImpl st b
    let e := obsSpec m b
    if a == e then none else some s!"state is\n  {reprStr a}\nSPEC.md says\n  {reprStr e}"

/-- 3. A command that answers an error changes nothing. -/
def propErrorChangesNothing : Prop' := fun cmds =>
  let b := boundFor cmds
  walk cmds fun _ _ st _ (st', r) _ =>
    if isError r && obsImpl st b != obsImpl st' b then
      some s!"answered {showReply r} but changed the state"
    else none

/-- 4. `order` always answers `order N`, numbered 1, 2, 3..., and every other command that
succeeds answers `.ok ""`. -/
def propOkReplies : Prop' := fun cmds => Id.run do
  let mut st := State.init
  let mut n := 0
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    match c, r with
    | .order, r =>
      n := n + 1
      if r != .ok s!"order {n}" then return some s!"at command {i}, order: answered {showReply r}, not order {n}"
    | _, .ok out =>
      if out != "" then return some s!"at command {i}, {showCmd c}: answered .ok {repr out}, not .ok \"\""
    | _, _ => pure ()
    st := st'
    i := i + 1
  return none

/-- 5. What is reserved of each SKU is what the placed orders have of it, and it is never more than
the stock: what is free is never less than nothing. -/
def propReserved : Prop' := fun cmds =>
  let b := boundFor cmds
  walk cmds fun _ _ _ _ (st, _) _ =>
    let placed := (List.range b).filterMap fun i =>
      match st.orders i with
      | some o => if o.status == .placed then some o else none
      | none => none
    seen.findSome? fun k =>
      let want := placed.foldl (fun acc o => acc + Spec.qtyIn o.lines k) 0
      if st.reserved k != want then
        some s!"reserved {k} is {st.reserved k}, the placed orders have {want}"
      else if st.reserved k > st.stock k then
        some s!"reserved {k} is {st.reserved k}, more than the stock {st.stock k}"
      else none

/-- 6. The stock of each SKU is what was received of it, less what the shipped orders took. -/
def propStock : Prop' := fun cmds => Id.run do
  let b := boundFor cmds
  let mut st := State.init
  let mut received : Sku → Nat := fun _ => 0
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    if let (.receive s q, .ok _) := (c, r) then
      let prev := received
      received := fun k => if k == s then prev k + q else prev k
    let shipped := (List.range b).filterMap fun j =>
      match st'.orders j with
      | some o => if o.status == .shipped then some o else none
      | none => none
    for k in seen do
      let took := shipped.foldl (fun acc o => acc + Spec.qtyIn o.lines k) 0
      if st'.stock k + took != received k then
        return some s!"at command {i}, {showCmd c}: stock {k} is {st'.stock k}, received {received k}, shipped {took}"
    st := st'
    i := i + 1
  return none

/-- 7. `run` is the commands done one after the other, ending in the state SPEC.md says. -/
def propRun : Prop' := fun cmds =>
  let b := boundFor cmds
  let folded := cmds.foldl (fun st c => (step st c).1) State.init
  let spec := cmds.foldl (fun m c => (Spec.step m c).1) Spec.M.init
  let a := obsImpl (run State.init cmds) b
  if a != obsImpl folded b then some s!"run gives\n  {reprStr a}\nstep after step gives\n  {reprStr (obsImpl folded b)}"
  else if a != obsSpec spec b then some s!"run gives\n  {reprStr a}\nSPEC.md says\n  {reprStr (obsSpec spec b)}"
  else none

/-- 8. `State.init` is the shop with nothing: no products, no stock, nothing reserved, no orders,
and the first order is order 1. -/
def propInit : Prop' := fun _ =>
  if obsImpl State.init 10 != obsSpec Spec.M.init 10 then some "State.init is not the shop with nothing"
  else if (step State.init .order).2 != .ok "order 1" then some "the first order is not order 1"
  else none

def properties : List (String × Prop') :=
  [("replies are what SPEC.md says", propReplies),
   ("state is what SPEC.md says", propState),
   ("an error changes nothing", propErrorChangesNothing),
   ("order answers order N, the rest .ok \"\"", propOkReplies),
   ("reserved is what placed orders have, and at most the stock", propReserved),
   ("stock is received less shipped", propStock),
   ("run is step after step", propRun),
   ("State.init is the shop with nothing", propInit)]

/-! ## Random commands -/

def pick {α} [Inhabited α] (g : StdGen) (xs : List α) : α × StdGen :=
  let (i, g) := randNat g 0 (xs.length - 1)
  (xs[i]!, g)

def genQty (g : StdGen) : Nat × StdGen :=
  let (z, g) := randNat g 0 9
  if z = 0 then (0, g) else randNat g 1 4

/-- A command, given how many orders have been made so far. -/
def genCmd (g : StdGen) (orders : Nat) : Cmd × StdGen :=
  let (kind, g) := randNat g 0 99
  let (s, g) := pick g skus
  let (q, g) := genQty g
  -- an order: now and then any number, else the last one made, else one that exists
  let (how, g) := randNat g 0 7
  let (any, g) := randNat g 0 (orders + 1)
  let (old, g) := randNat g 1 (max orders 1)
  let o := if how = 0 || orders = 0 then any else if how ≤ 4 then orders else old
  let c :=
    if kind < 4 then .product s
    else if kind < 24 then .receive s q
    else if kind < 34 then .order
    else if kind < 64 then .add o s q
    else if kind < 80 then .place o
    else if kind < 92 then .ship o
    else .cancel o
  (c, g)

/-- Some products first (most of the time not all of them, so that some SKUs are unknown), then
random commands. -/
def genCmds (g : StdGen) : List Cmd × StdGen := Id.run do
  let (np, g) := randNat g 0 4
  let (len, g0) := randNat g 0 50
  let mut g := g0
  let mut orders := 0
  let mut acc : Array Cmd := (skus.take np).toArray.map .product
  for _ in [0:len] do
    let (c, g') := genCmd g orders
    g := g'
    if c == .order then orders := orders + 1
    acc := acc.push c
  return (acc.toList, g)

/-- Removes commands while the property still fails, to show a small counterexample. -/
partial def shrink (p : Prop') (cmds : List Cmd) : List Cmd :=
  let rec go (i : Nat) (cmds : List Cmd) : List Cmd :=
    if i ≥ cmds.length then cmds
    else
      let smaller := cmds.eraseIdx i
      if (p smaller).isSome then go i smaller else go (i + 1) cmds
  let r := go 0 cmds
  if r.length < cmds.length then shrink p r else r

def tests : Nat := 5000
def seed : Nat := 20261222

def main : IO UInt32 := do
  let mut failed := false
  for (name, p) in properties do
    let mut g := mkStdGen seed
    let mut bad : Option (List Cmd) := none
    for _ in [0:tests] do
      let (cmds, g') := genCmds g
      g := g'
      if (p cmds).isSome then
        bad := some cmds
        break
    match bad with
    | none => IO.println s!"ok    {name} ({tests} tests)"
    | some cmds =>
      failed := true
      let small := shrink p cmds
      IO.println s!"FAIL  {name}"
      IO.println s!"  counterexample: {reprStr small}"
      IO.println s!"  {(p small).getD ""}"
  return if failed then 1 else 0
