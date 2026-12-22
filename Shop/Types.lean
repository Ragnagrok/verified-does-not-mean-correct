/-
The shop of the first session of Hago's benchmark (bench/agents/long/SPEC-1.md),
without the parsing and without prices: products, stock, and orders that are
drafted, placed, shipped or cancelled. These are its types, which the
implementation, the reference and the specification share; no mutant touches
this file.
-/
namespace Shop

abbrev Sku := String

inductive Status where
  | draft | placed | shipped | cancelled
  deriving DecidableEq, Repr, Inhabited

def Status.name : Status → String
  | .draft => "draft"
  | .placed => "placed"
  | .shipped => "shipped"
  | .cancelled => "cancelled"

structure Order where
  lines  : List (Sku × Nat)
  status : Status
  deriving DecidableEq, Repr

structure State where
  known    : Sku → Bool
  stock    : Sku → Nat
  reserved : Sku → Nat
  orders   : Nat → Option Order
  next     : Nat

def State.init : State := ⟨fun _ => false, fun _ => 0, fun _ => 0, fun _ => none, 1⟩

inductive Cmd where
  | product (sku : Sku)
  | receive (sku : Sku) (qty : Nat)
  | order
  | add (order : Nat) (sku : Sku) (qty : Nat)
  | place (order : Nat)
  | ship (order : Nat)
  | cancel (order : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Reply where
  | ok (out : String)
  | error (why : String)
  deriving DecidableEq, Repr

/-- How much of a SKU the lines of an order ask for. -/
def demand : List (Sku × Nat) → Sku → Nat
  | [], _ => 0
  | (k, q) :: ls, s => (if k = s then q else 0) + demand ls s

end Shop
