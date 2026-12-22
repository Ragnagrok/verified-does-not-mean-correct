import Shop.Impl
/-
The specification I wrote, as a careful engineer would: five properties that
SPEC-1.md implies. `Shop/Proofs.lean` proves all five, with no `sorry` and no
axiom of ours.
-/
namespace Shop

/-- `f 0 + f 1 + … + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def demandOf (st : State) (o : Nat) (k : Sku) : Nat :=
  match st.orders o with
  | some ord => demand ord.lines k
  | none => 0

/-- What the placed orders have reserved of a SKU. -/
def placedDemand (st : State) (k : Sku) : Nat :=
  sumTo st.next fun i =>
    match st.orders i with
    | some ord => if ord.status = .placed then demand ord.lines k else 0
    | none => 0

def Reply.accepted : Reply → Bool
  | .ok _ => true
  | .error _ => false

def Reachable (st : State) : Prop := ∃ cmds, st = run State.init cmds

/-- 1. What is reserved of a product is never more than there is. -/
def FreeNeverNegative : Prop :=
  ∀ st, Reachable st → ∀ k, st.reserved k ≤ st.stock k

/-- 2. What is reserved is exactly what the placed orders ask for. -/
def ReservedIsPlaced : Prop :=
  ∀ st, Reachable st → ∀ k, st.reserved k = placedDemand st k

/-- 3. Stock changes only when a receive adds to it, or a ship takes exactly
    what the order had. -/
def StockMovesOnlyByReceiveAndShip : Prop :=
  ∀ st, Reachable st → ∀ c k,
    let (st', r) := step st c
    match c with
    | .receive s q => st'.stock k = st.stock k + (if r.accepted ∧ k = s then q else 0)
    | .ship o => r.accepted → st'.stock k + demandOf st o k = st.stock k
    | _ => st'.stock k = st.stock k

/-- 4. A command that answers with an error changes nothing. -/
def ErrorsChangeNothing : Prop :=
  ∀ st c, (step st c).2.accepted = false → (step st c).1 = st

/-- 5. A shipped or cancelled order never changes again. -/
def FinishedOrdersStay : Prop :=
  ∀ st, Reachable st → ∀ c o ord, st.orders o = some ord →
    (ord.status = .shipped ∨ ord.status = .cancelled) →
    (step st c).1.orders o = some ord

end Shop
