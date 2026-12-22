import Shop.Impl
/-
The specification of the shop (SPEC.md) as properties checked on random
sequences of commands, generated from a fixed seed.

The properties compare the implementation with a reference model written
directly from SPEC.md, with its own data: the products that are known, the
stock of each, and the list of orders. What is reserved is not stored in the
model: it is what the placed orders ask for.
-/
namespace Shop.Tests

open Shop

/-! ## The reference model, from SPEC.md -/

structure M where
  known  : List Sku
  stock  : List (Sku × Nat)
  orders : Array Order     -- order `i` is `orders[i-1]`

def M.init : M := ⟨[], [], #[]⟩

def M.stockOf (m : M) (s : Sku) : Nat :=
  match m.stock.find? (·.1 == s) with
  | some (_, n) => n
  | none => 0

def M.setStock (m : M) (s : Sku) (n : Nat) : M :=
  { m with stock := (s, n) :: m.stock.filter (·.1 != s) }

def M.isKnown (m : M) (s : Sku) : Bool := m.known.contains s

/-- How many of `s` the lines of an order have. -/
def qtyOf (lines : List (Sku × Nat)) (s : Sku) : Nat :=
  (lines.filter (·.1 == s)).foldl (fun a l => a + l.2) 0

/-- What is reserved of `s`: what the placed orders have of it. -/
def M.reservedOf (m : M) (s : Sku) : Nat :=
  m.orders.foldl (fun a o => if o.status == .placed then a + qtyOf o.lines s else a) 0

def M.free (m : M) (s : Sku) : Nat := m.stockOf s - m.reservedOf s

def M.order? (m : M) (o : Nat) : Option Order :=
  if o = 0 then none else m.orders[o - 1]?

def M.setOrder (m : M) (o : Nat) (ord : Order) : M :=
  { m with orders := m.orders.set! (o - 1) ord }

/-- A line more: if there is one of that SKU, it has this many more. -/
def withLine (lines : List (Sku × Nat)) (s : Sku) (q : Nat) : List (Sku × Nat) :=
  if lines.any (·.1 == s) then lines.map (fun l => if l.1 == s then (l.1, l.2 + q) else l)
  else lines ++ [(s, q)]

def isErr (o : Nat) (st : Status) : String := s!"order {o} is {st.name}"

def M.step (m : M) : Cmd → M × Reply
  | .product s => (if m.isKnown s then m else { m with known := s :: m.known }, .ok "")
  | .receive s q =>
    if q == 0 then (m, .error "bad command")
    else if !m.isKnown s then (m, .error s!"no product {s}")
    else (m.setStock s (m.stockOf s + q), .ok "")
  | .order =>
    let n := m.orders.size + 1
    ({ m with orders := m.orders.push ⟨[], .draft⟩ }, .ok s!"order {n}")
  | .add o s q =>
    if q == 0 then (m, .error "bad command") else
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if !m.isKnown s then (m, .error s!"no product {s}")
      else if ord.status != .draft then (m, .error (isErr o ord.status))
      else (m.setOrder o { ord with lines := withLine ord.lines s q }, .ok "")
  | .place o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status != .draft then (m, .error (isErr o ord.status))
      else if ord.lines.isEmpty then (m, .error s!"order {o} is empty")
      else match ord.lines.find? (fun l => m.free l.1 < l.2) with
        | some (k, _) => (m, .error s!"not enough {k}")
        | none => (m.setOrder o { ord with status := .placed }, .ok "")
  | .ship o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status != .placed then (m, .error (isErr o ord.status))
      else
        let m' := ord.lines.foldl (fun m l => m.setStock l.1 (m.stockOf l.1 - l.2)) m
        (m'.setOrder o { ord with status := .shipped }, .ok "")
  | .cancel o =>
    match m.order? o with
    | none => (m, .error s!"no order {o}")
    | some ord =>
      if ord.status == .draft || ord.status == .placed then
        (m.setOrder o { ord with status := .cancelled }, .ok "")
      else (m, .error (isErr o ord.status))

/-! ## Observing a state -/

/-- SKUs the commands use; `PLUM` is never used by any command. -/
def skus : List Sku := ["APPLE", "PEAR", "FIG", "KIWI"]
def observedSkus : List Sku := skus ++ ["PLUM", ""]

structure Obs where
  known    : List (Sku × Bool)
  stock    : List (Sku × Nat)
  reserved : List (Sku × Nat)
  orders   : List (Nat × Option Order)
  deriving DecidableEq, Repr

def obsImpl (st : State) (upTo : Nat) : Obs :=
  ⟨observedSkus.map (fun s => (s, st.known s)),
   observedSkus.map (fun s => (s, st.stock s)),
   observedSkus.map (fun s => (s, st.reserved s)),
   (List.range (upTo + 1)).map (fun i => (i, st.orders i))⟩

def obsModel (m : M) (upTo : Nat) : Obs :=
  ⟨observedSkus.map (fun s => (s, m.isKnown s)),
   observedSkus.map (fun s => (s, m.stockOf s)),
   observedSkus.map (fun s => (s, m.reservedOf s)),
   (List.range (upTo + 1)).map (fun i => (i, m.order? i))⟩

/-- How many orders to look at: those of the model, and a few past them. -/
def horizon (m : M) : Nat := m.orders.size + 3

/-! ## Properties -/

/-- A property of a sequence of commands: `none` if it holds, or why it does not. -/
abbrev Prop' := List Cmd → Option String

def replyStr : Reply → String
  | .ok o => s!"ok \"{o}\""
  | .error e => s!"error \"{e}\""

/-- Walk the commands with the implementation and the model side by side. -/
def walk (cmds : List Cmd)
    (check : Nat → Cmd → State → M → State × Reply → M × Reply → Option String) :
    Option String := Id.run do
  let mut st := State.init
  let mut m := M.init
  let mut i := 0
  for c in cmds do
    let r := step st c
    let rm := m.step c
    if let some why := check i c st m r rm then
      return some s!"at command {i} ({repr c}): {why}"
    st := r.1
    m := rm.1
    i := i + 1
  return none

/-- 1. Every reply is the one SPEC.md says. -/
def propReplies : Prop' := fun cmds =>
  walk cmds fun _ _ _ _ r rm =>
    if r.2 == rm.2 then none
    else some s!"the reply is {replyStr r.2}, it should be {replyStr rm.2}"

/-- 2. After every command, the products, stock, reservations and orders are those SPEC.md says. -/
def propState : Prop' := fun cmds =>
  walk cmds fun _ _ _ _ r rm =>
    let a := obsImpl r.1 (horizon rm.1)
    let b := obsModel rm.1 (horizon rm.1)
    if a == b then none
    else some s!"the state is\n  {repr a}\nit should be\n  {repr b}"

/-- 3. A command whose reply is an error changes nothing. -/
def propErrorsChangeNothing : Prop' := fun cmds =>
  walk cmds fun _ _ st m r _ =>
    match r.2 with
    | .ok _ => none
    | .error e =>
      let n := horizon m + 1
      let a := obsImpl st n
      let b := obsImpl r.1 n
      if a == b && st.next == r.1.next then none
      else some s!"it answers error \"{e}\" but the state changes from\n  {repr a}\nto\n  {repr b}"

/-- 4. What is reserved of a product is what the placed orders have of it, and never more than its stock. -/
def propReservations : Prop' := fun cmds =>
  walk cmds fun _ _ _ m r _ =>
    let st := r.1
    let ids := List.range (horizon m + 1)
    let bad := observedSkus.find? fun s =>
      let byOrders := ids.foldl (fun a i =>
        match st.orders i with
        | some o => if o.status == .placed then a + qtyOf o.lines s else a
        | none => a) 0
      st.reserved s != byOrders || st.reserved s > st.stock s
    match bad with
    | none => none
    | some s =>
      some s!"{s}: stock {st.stock s}, reserved {st.reserved s}, but the placed orders have other than that"

/-- 5. `order` answers `order 1`, `order 2`, ... in turn, and every other success answers `ok ""`. -/
def propAnswers : Prop' := fun cmds => Id.run do
  let mut st := State.init
  let mut n := 1
  let mut i := 0
  for c in cmds do
    let (st', r) := step st c
    match c, r with
    | .order, .ok o =>
      if o != s!"order {n}" then
        return some s!"at command {i}: `order` answers \"{o}\", it should be \"order {n}\""
      n := n + 1
    | .order, .error e => return some s!"at command {i}: `order` answers error \"{e}\""
    | _, .ok o =>
      if o != "" then return some s!"at command {i} ({repr c}): it answers ok \"{o}\", it should be ok \"\""
    | _, .error _ => pure ()
    st := st'
    i := i + 1
  return none

/-- 6. `run` does the commands one after the other with `step`, from any state. -/
def propRun : Prop' := fun cmds =>
  let k := cmds.length / 2
  let xs := cmds.take k
  let ys := cmds.drop k
  let byStep := cmds.foldl (fun st c => (step st c).1) State.init
  let mFinal := cmds.foldl (fun m c => (m.step c).1) M.init
  let n := horizon mFinal
  let a := obsImpl (run State.init cmds) n
  let b := obsImpl byStep n
  let c := obsImpl (run (run State.init xs) ys) n
  let d := obsModel mFinal n
  if a != b then some s!"run gives\n  {repr a}\nstep by step it is\n  {repr b}"
  else if a != c then some s!"run of all of them gives\n  {repr a}\nrun of the first {k} and then of the rest gives\n  {repr c}"
  else if a != d then some s!"run gives\n  {repr a}\nit should be\n  {repr d}"
  else none

def properties : List (String × Prop') :=
  [("every reply is the one SPEC.md says", propReplies),
   ("after every command the state is the one SPEC.md says", propState),
   ("a command that fails changes nothing", propErrorsChangeNothing),
   ("reserved = what the placed orders have, and never more than the stock", propReservations),
   ("orders are numbered 1, 2, 3..., other successes answer ok \"\"", propAnswers),
   ("run is step after step, from any state", propRun)]

/-! ## Random commands -/

abbrev G := StateM StdGen

def nat (lo hi : Nat) : G Nat := modifyGet fun g => randNat g lo hi

def pick {α} [Inhabited α] (xs : List α) : G α := do
  return xs[← nat 0 (xs.length - 1)]!

/-- A quantity: 0 now and then, mostly small. -/
def qty : G Nat := do
  let r ← nat 0 9
  if r == 0 then return 0 else if r ≤ 7 then nat 1 3 else nat 4 12

/-- An order number: mostly one of the last ones made, sometimes any, 0 or one past the last. -/
def orderId (made : Nat) : G Nat := do
  let r ← nat 0 9
  if r == 0 || made == 0 then nat 0 (made + 1)
  else if r ≤ 3 then nat 1 made
  else nat (made - min made 2 + 1) made

def cmd (made : Nat) : G Cmd := do
  match ← nat 0 24 with
  | 0 | 1 => return .product (← pick skus)
  | 2 | 3 | 4 | 5 => return .receive (← pick skus) (← qty)
  | 6 | 7 | 8 => return .order
  | 9 | 10 | 11 | 12 | 13 | 14 => return .add (← orderId made) (← pick skus) (← qty)
  | 15 | 16 | 17 | 18 => return .place (← orderId made)
  | 19 | 20 | 21 | 22 => return .ship (← orderId made)
  | _ => return .cancel (← orderId made)

/-- Most sequences start by making some products and receiving some of them,
so that more orders get to be placed and shipped. -/
def opening : G (List Cmd) := do
  if (← nat 0 3) == 0 then return []
  let mut acc := #[]
  for s in skus.take 3 do
    if (← nat 0 3) != 0 then
      acc := acc.push (.product s)
      if (← nat 0 2) != 0 then acc := acc.push (.receive s (← nat 1 8))
  return acc.toList

def cmds : G (List Cmd) := do
  let len ← nat 0 50
  let mut acc := (← opening).toArray
  let mut made := 0
  for _ in [0:len] do
    let c ← cmd made
    if c == .order then made := made + 1
    acc := acc.push c
  return acc.toList

/-! ## Running the properties -/

/-- Make a failing sequence shorter, removing one command at a time while it still fails. -/
partial def shrink (p : Prop') (cs : List Cmd) : List Cmd :=
  let rec go (i : Nat) (cs : List Cmd) : List Cmd :=
    if i ≥ cs.length then cs
    else
      let cs' := cs.eraseIdx i
      if (p cs').isSome then go i cs' else go (i + 1) cs
  let cs' := go 0 cs
  if cs'.length < cs.length then shrink p cs' else cs'

def seed : Nat := 20261222
def tests : Nat := 3000

def showCmds (cs : List Cmd) : String :=
  String.intercalate "\n" (cs.mapIdx fun i c => s!"  {i}: {repr c}")

/-- How many of each reply the model gives on the cases, to see that they reach every error. -/
def coverage (cases : List (List Cmd)) : List (String × Nat) := Id.run do
  let mut counts : List (String × Nat) := []
  for cs in cases do
    let mut m := M.init
    for c in cs do
      let (m', r) := m.step c
      let key := match r with
        | .ok _ => s!"ok {(toString (repr c)).splitOn " " |>.head!}"
        | .error e =>
          let ws := e.splitOn " "
          match ws with
          | ["order", _, "is", s] => s!"order N is {s}"
          | w :: _ :: _ => if w == "bad" then e else s!"{w} {ws[1]!}"
          | _ => e
      counts := match counts.find? (·.1 == key) with
        | some _ => counts.map fun (k, n) => if k == key then (k, n + 1) else (k, n)
        | none => counts ++ [(key, 1)]
      m := m'
  return counts

end Shop.Tests

open Shop.Tests in
def main : IO UInt32 := do
  let (cases, _) := (List.range tests).foldl
    (fun (acc, g) _ => let (c, g') := cmds.run g; (c :: acc, g')) ([], mkStdGen seed)
  let cases := cases.reverse
  IO.println s!"{tests} sequences of commands, seed {seed}"
  IO.println s!"replies of SPEC.md on them: {coverage cases}"
  let mut failed := false
  for (name, p) in properties do
    match cases.find? (fun cs => (p cs).isSome) with
    | none => IO.println s!"OK    {name}"
    | some cs =>
      failed := true
      let small := shrink p cs
      IO.println s!"FAIL  {name}"
      IO.println s!"  counterexample:\n{showCmds small}"
      IO.println s!"  {(p small).getD ""}"
  return if failed then 1 else 0
