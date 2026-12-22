import Shop.Types
/-
A frozen copy of the original implementation, for the differential check:
what a mutant answers is compared with what this answers. It is the oracle that
knows what the shop should do, as `ref.py` is in Hago's benchmark.
-/
namespace Shop.Ref
open Shop

/-- A line more: if the order has one of that SKU, that line has this many more. -/
def addLine : List (Sku × Nat) → Sku → Nat → List (Sku × Nat)
  | [], s, q => [(s, q)]
  | (k, q') :: ls, s, q => if k = s then (k, q' + q) :: ls else (k, q') :: addLine ls s q

/-- The first line, in the order they were added, of which there is not enough free. -/
def short (st : State) (lines : List (Sku × Nat)) : Option Sku :=
  (lines.find? fun l => st.stock l.1 < st.reserved l.1 + demand lines l.1).map (·.1)

def setOrder (st : State) (o : Nat) (ord : Order) : State :=
  { st with orders := fun i => if i = o then some ord else st.orders i }

def step (st : State) : Cmd → State × Reply
  | .product s => ({ st with known := fun k => k == s || st.known k }, .ok "")
  | .receive s q =>
    if q = 0 then (st, .error "bad command")
    else if !st.known s then (st, .error s!"no product {s}")
    else ({ st with stock := fun k => if k = s then st.stock k + q else st.stock k }, .ok "")
  | .order =>
    ({ st with orders := fun i => if i = st.next then some ⟨[], .draft⟩ else st.orders i,
               next := st.next + 1 }, .ok s!"order {st.next}")
  | .add o s q =>
    if q = 0 then (st, .error "bad command") else
    match st.orders o with
    | none => (st, .error s!"no order {o}")
    | some ord =>
      if !st.known s then (st, .error s!"no product {s}")
      else if ord.status ≠ .draft then (st, .error s!"order {o} is {ord.status.name}")
      else (setOrder st o { ord with lines := addLine ord.lines s q }, .ok "")
  | .place o =>
    match st.orders o with
    | none => (st, .error s!"no order {o}")
    | some ord =>
      if ord.status ≠ .draft then (st, .error s!"order {o} is {ord.status.name}")
      else if ord.lines = [] then (st, .error s!"order {o} is empty")
      else match short st ord.lines with
        | some k => (st, .error s!"not enough {k}")
        | none =>
          ({ setOrder st o { ord with status := .placed } with
              reserved := fun k => st.reserved k + demand ord.lines k }, .ok "")
  | .ship o =>
    match st.orders o with
    | none => (st, .error s!"no order {o}")
    | some ord =>
      if ord.status ≠ .placed then (st, .error s!"order {o} is {ord.status.name}")
      else
        ({ setOrder st o { ord with status := .shipped } with
            stock := fun k => st.stock k - demand ord.lines k,
            reserved := fun k => st.reserved k - demand ord.lines k }, .ok "")
  | .cancel o =>
    match st.orders o with
    | none => (st, .error s!"no order {o}")
    | some ord =>
      match ord.status with
      | .draft => (setOrder st o { ord with status := .cancelled }, .ok "")
      | .placed =>
        ({ setOrder st o { ord with status := .cancelled } with
            reserved := fun k => st.reserved k - demand ord.lines k }, .ok "")
      | s => (st, .error s!"order {o} is {s.name}")

def run (st : State) (cmds : List Cmd) : State :=
  cmds.foldl (fun st c => (step st c).1) st

end Shop.Ref
