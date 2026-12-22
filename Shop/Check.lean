import Shop.Spec
import Shop.Ref
/-
The same five properties of `Shop/Spec.lean`, checked by running the program
instead of proving them: every sequence of up to `depth` commands over a small
shop (two products, quantities 1 and 2, two orders), and then random sequences
of 40 commands over a bigger one. Beside the properties, the differential check:
what the implementation answers, and the state it leaves, against `Shop.Ref`.

`lake exe check` prints, for each property, the first counterexample, or `ok`.
-/
namespace Shop

structure Scope where
  skus   : List Sku
  qtys   : List Nat
  orders : List Nat

def Scope.cmds (sc : Scope) : List Cmd :=
  sc.skus.map .product
  ++ (sc.skus.flatMap fun s => sc.qtys.map (.receive s))
  ++ [.order]
  ++ (sc.orders.flatMap fun o => sc.skus.flatMap fun s => sc.qtys.map (.add o s))
  ++ sc.orders.map .place ++ sc.orders.map .ship ++ sc.orders.map .cancel

/-- What can be seen of a state: what there is of each product, and the orders. -/
def observe (sc : Scope) (st : State) : List String :=
  (sc.skus.map fun k => s!"{k} {st.known k} {st.stock k} {st.reserved k}")
  ++ ((List.range (st.next + 1)).map fun i => s!"{i} {repr (st.orders i)}")
  ++ [s!"next {st.next}"]

def finished (oo : Option Order) : Bool :=
  match oo with
  | some ord => ord.status == .shipped || ord.status == .cancelled
  | none => false

/-- Which of the five properties a step breaks, and whether it differs from the reference. -/
def broken (sc : Scope) (st ref : State) (c : Cmd) : List String :=
  let (st', r) := step st c
  let (ref', rr) := Ref.step ref c
  let p1 := sc.skus.all fun k => st'.reserved k ≤ st'.stock k
  let p2 := sc.skus.all fun k => st'.reserved k == placedDemand st' k
  let p3 := sc.skus.all fun k =>
    match c with
    | .receive s q => st'.stock k == st.stock k + (if r.accepted && k == s then q else 0)
    | .ship o => !r.accepted || st'.stock k + demandOf st o k == st.stock k
    | _ => st'.stock k == st.stock k
  let p4 := r.accepted || observe sc st' == observe sc st
  let p5 := (List.range (st.next + 1)).all fun o =>
    !finished (st.orders o) || st'.orders o == st.orders o
  let same := r == rr && observe sc st' == observe sc ref'
  (if p1 then [] else ["FreeNeverNegative"])
  ++ (if p2 then [] else ["ReservedIsPlaced"])
  ++ (if p3 then [] else ["StockMovesOnlyByReceiveAndShip"])
  ++ (if p4 then [] else ["ErrorsChangeNothing"])
  ++ (if p5 then [] else ["FinishedOrdersStay"])
  ++ (if same then [] else ["Reference"])

abbrev Found := List (String × List Cmd)

def record (found : Found) (names : List String) (trace : List Cmd) : Found :=
  names.foldl (fun f n => if f.any (·.1 == n) then f else f ++ [(n, trace.reverse)]) found

/-- Every sequence of up to `depth` commands. -/
partial def exhaust (sc : Scope) (cmds : List Cmd) :
    Nat → State → State → List Cmd → Found → Found
  | 0, _, _, _, found => found
  | d + 1, st, ref, trace, found =>
    cmds.foldl (fun found c =>
      let found := record found (broken sc st ref c) (c :: trace)
      exhaust sc cmds d (step st c).1 (Ref.step ref c).1 (c :: trace) found) found

def randomRuns (sc : Scope) (cmds : List Cmd) (runs len : Nat) (seed : Nat) : Found := Id.run do
  let mut g := mkStdGen seed
  let mut found : Found := []
  for _ in [0:runs] do
    let mut st := State.init
    let mut ref := State.init
    let mut trace : List Cmd := []
    for _ in [0:len] do
      let (i, g') := randNat g 0 (cmds.length - 1)
      g := g'
      let c := cmds[i]!
      found := record found (broken sc st ref c) (c :: trace)
      st := (step st c).1
      ref := (Ref.step ref c).1
      trace := c :: trace
  return found

end Shop

open Shop in
def main (args : List String) : IO UInt32 := do
  let depth := (args.head? >>= String.toNat?).getD 5
  let small : Scope := ⟨["A", "B"], [1, 2], [1, 2]⟩
  let big : Scope := ⟨["A", "B", "C"], [1, 2, 3], [1, 2, 3, 4]⟩
  let found := exhaust small small.cmds depth State.init State.init [] []
  let found := record found [] [] ++ (randomRuns big big.cmds 20000 40 42).filter
    fun f => !found.any (·.1 == f.1)
  for name in ["FreeNeverNegative", "ReservedIsPlaced", "StockMovesOnlyByReceiveAndShip",
               "ErrorsChangeNothing", "FinishedOrdersStay", "Reference"] do
    match found.find? (·.1 == name) with
    | some (_, trace) => IO.println s!"{name}: broken by {repr trace}"
    | none => IO.println s!"{name}: ok"
  return if found.isEmpty then 0 else 1
