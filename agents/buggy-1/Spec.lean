import Shop.Impl
/-
The specification of SPEC.md, as theorems about `Shop.step`, `Shop.run` and `Shop.State.init`.
-/
namespace Shop

/-! ## Words the specification is written in -/

/-- A state the shop can be in: the one it reaches from `State.init` by some commands. -/
def Reachable (st : State) : Prop := ∃ cmds, run State.init cmds = st

/-- What is free of a product: what there is of it and is not reserved. -/
def free (st : State) (k : Sku) : Nat := st.stock k - st.reserved k

/-- The lines of an order with a line more: if it has one of that SKU, that line has this many
more; if not, the new line comes after the others. -/
def withLine (lines : List (Sku × Nat)) (s : Sku) (q : Nat) : List (Sku × Nat) :=
  if lines.any (fun l => decide (l.1 = s)) then
    lines.map (fun l => if l.1 = s then (l.1, l.2 + q) else l)
  else lines ++ [(s, q)]

/-- How much of a SKU an order holds reserved: what it has, if it is placed, and nothing if not. -/
def placedOf : Option Order → Sku → Nat
  | some ⟨ls, .placed⟩, k => demand ls k
  | _, _ => 0

/-- How much of a SKU the placed orders among the first `n` numbers have. -/
def placedDemand (orders : Nat → Option Order) (k : Sku) : Nat → Nat
  | 0 => 0
  | n + 1 => placedDemand orders k n + placedOf (orders n) k

/-! ## Lemmas -/

theorem placedOf_placed {ord : Order} (h : ord.status = .placed) (k : Sku) :
    placedOf (some ord) k = demand ord.lines k := by
  obtain ⟨ls, s⟩ := ord
  cases s <;> simp_all [placedOf]

theorem placedOf_not_placed {ord : Order} (h : ord.status ≠ .placed) (k : Sku) :
    placedOf (some ord) k = 0 := by
  obtain ⟨ls, s⟩ := ord
  cases s <;> simp_all [placedOf]

theorem placedDemand_congr {f g : Nat → Option Order} {k : Sku} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : placedDemand f k n = placedDemand g k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [placedDemand]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem placedDemand_update {f : Nat → Option Order} {k : Sku} {o n : Nat} (v : Option Order)
    (ho : o < n) :
    placedDemand (fun i => if i = o then v else f i) k n + placedOf (f o) k
      = placedDemand f k n + placedOf v k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [placedDemand]
    by_cases hn : n = o
    · subst hn
      rw [placedDemand_congr (g := f) (fun i hi => by simp; omega)]
      simp; omega
    · have := ih (by omega)
      simp [hn]; omega

theorem demand_pos_mem {ls : List (Sku × Nat)} {k : Sku} (h : demand ls k ≠ 0) :
    ∃ l ∈ ls, l.1 = k := by
  induction ls with
  | nil => simp [demand] at h
  | cons l ls ih =>
    obtain ⟨k', q'⟩ := l
    by_cases hk : k' = k
    · exact ⟨(k', q'), by simp, hk⟩
    · simp [demand, hk] at h
      obtain ⟨l, hl, e⟩ := ih h
      exact ⟨l, by simp [hl], e⟩

theorem demand_not_mem {ls : List (Sku × Nat)} {k : Sku} (h : k ∉ ls.map Prod.fst) :
    demand ls k = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨k', q'⟩ := l
    simp at h
    have hk : k' ≠ k := fun e => h.1 e.symm
    simp [demand, hk]
    exact ih (by simpa using h.2)

theorem demand_mem {ls : List (Sku × Nat)} {k : Sku} {q : Nat} (hn : (ls.map Prod.fst).Nodup)
    (hm : (k, q) ∈ ls) : demand ls k = q := by
  induction ls with
  | nil => simp at hm
  | cons l ls ih =>
    obtain ⟨k', q'⟩ := l
    simp [List.nodup_cons] at hn
    simp at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · simp [demand]
      exact demand_not_mem (by simpa using hn.1)
    · have hk : k' ≠ k := by
        intro e; subst e; exact hn.1 q hm
      simp [demand, hk]
      exact ih hn.2 hm

theorem withLine_not_mem {ls : List (Sku × Nat)} {s : Sku} (h : s ∉ ls.map Prod.fst) (q : Nat) :
    ls.map (fun l => if l.1 = s then (l.1, l.2 + q) else l) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : l.1 ≠ s := fun e => h.1 e.symm
    simp [hk]
    exact ih h.2

theorem addLine_eq_withLine {ls : List (Sku × Nat)} (hn : (ls.map Prod.fst).Nodup) (s : Sku)
    (q : Nat) : addLine ls s q = withLine ls s q := by
  induction ls with
  | nil => simp [addLine, withLine]
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    simp [List.nodup_cons] at hn
    by_cases hk : k = s
    · subst hk
      simp [addLine, withLine]
      exact (withLine_not_mem (by simpa using hn.1) q).symm
    · rw [addLine, ite_eq_right hk, ih hn.2]
      simp only [withLine, List.any_cons, hk, decide_false, Bool.false_or]
      split <;> simp [hk]

theorem mem_keys_addLine {ls : List (Sku × Nat)} {s x : Sku} {q : Nat}
    (h : x ∈ (addLine ls s q).map Prod.fst) : x ∈ ls.map Prod.fst ∨ x = s := by
  induction ls with
  | nil => simp [addLine] at h; exact Or.inr h
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    by_cases hk : k = s
    · simp [addLine, hk] at h
      subst hk
      rcases h with h | ⟨b, h⟩
      · simp [h]
      · exact Or.inl (by simp; exact Or.inr ⟨b, h⟩)
    · simp [addLine, hk] at h
      rcases h with h | ⟨b, h⟩
      · simp [h]
      · rcases ih (by simp; exact ⟨b, h⟩) with h' | h'
        · simp at h'; obtain ⟨c, h'⟩ := h'; exact Or.inl (by simp; exact Or.inr ⟨c, h'⟩)
        · exact Or.inr h'

theorem nodup_addLine {ls : List (Sku × Nat)} (hn : (ls.map Prod.fst).Nodup) (s : Sku) (q : Nat) :
    ((addLine ls s q).map Prod.fst).Nodup := by
  induction ls with
  | nil => simp [addLine]
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    have hn' := hn
    simp [List.nodup_cons] at hn
    by_cases hk : k = s
    · simpa [addLine, hk] using hn'
    · simp only [addLine, ite_eq_right hk, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hn.2⟩
      rcases mem_keys_addLine hm with h | h
      · simp at h; obtain ⟨b, h⟩ := h; exact hn.1 b h
      · exact hk h

theorem pos_addLine {ls : List (Sku × Nat)} (hp : ∀ l ∈ ls, 0 < l.2) {s : Sku} {q : Nat} (hq : 0 < q) :
    ∀ l ∈ addLine ls s q, 0 < l.2 := by
  induction ls with
  | nil => simp [addLine]; exact hq
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    have h0 : 0 < q' := hp (k, q') (by simp)
    by_cases hk : k = s
    · simp [addLine, hk]
      refine ⟨by omega, fun a b h => hp (a, b) (by simp [h])⟩
    · simp only [addLine, ite_eq_right hk, List.mem_cons]
      rintro l (rfl | hl)
      · exact h0
      · exact ih (fun l hl => hp l (by simp [hl])) l hl

theorem find?_first {p : Sku × Nat → Bool} {pre post : List (Sku × Nat)} {x : Sku × Nat}
    (hpre : ∀ y ∈ pre, p y = false) (hx : p x = true) :
    (pre ++ x :: post).find? p = some x := by
  induction pre with
  | nil => simp [hx]
  | cons y pre ih =>
    show List.find? p (y :: (pre ++ x :: post)) = some x
    simp only [List.find?, hpre y (by simp)]
    exact ih (fun z hz => hpre z (by simp [hz]))

/-! ## The invariant of the reachable states -/

structure Inv (st : State) : Prop where
  next_pos : 1 ≤ st.next
  orders_isSome : ∀ i, (st.orders i).isSome = true ↔ 1 ≤ i ∧ i < st.next
  lines_nodup : ∀ i ord, st.orders i = some ord → (ord.lines.map Prod.fst).Nodup
  lines_pos : ∀ i ord, st.orders i = some ord → ∀ l ∈ ord.lines, 0 < l.2
  reserved_eq : ∀ k, st.reserved k = placedDemand st.orders k st.next
  reserved_le : ∀ k, st.reserved k ≤ st.stock k

theorem inv_init : Inv State.init where
  next_pos := by simp [State.init]
  orders_isSome := by intro i; simp [State.init]; omega
  lines_nodup := by simp [State.init]
  lines_pos := by simp [State.init]
  reserved_eq := by intro k; simp [State.init, placedDemand, placedOf]
  reserved_le := by simp [State.init]

theorem placedOf_le_placedDemand {f : Nat → Option Order} {k : Sku} {o n : Nat} (ho : o < n) :
    placedOf (f o) k ≤ placedDemand f k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [placedDemand]
    by_cases hn : o = n
    · subst hn; omega
    · have := ih (by omega); omega

theorem lt_next_of_some {st : State} (h : Inv st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) : o < st.next := by
  have := (h.orders_isSome o).1 (by simp [ho]); omega

theorem inv_setOrder {st : State} (h : Inv st) {o : Nat} {ord ord' : Order}
    (ho : st.orders o = some ord)
    (hn : (ord'.lines.map Prod.fst).Nodup) (hp : ∀ l ∈ ord'.lines, 0 < l.2) :
    (∀ i, ((setOrder st o ord').orders i).isSome = true ↔ 1 ≤ i ∧ i < st.next) ∧
    (∀ i x, (setOrder st o ord').orders i = some x → (x.lines.map Prod.fst).Nodup) ∧
    (∀ i x, (setOrder st o ord').orders i = some x → ∀ l ∈ x.lines, 0 < l.2) := by
  refine ⟨fun i => ?_, fun i x hx => ?_, fun i x hx => ?_⟩
  · by_cases hi : i = o
    · subst hi; simp only [setOrder]; rw [← h.orders_isSome]; simp [ho]
    · simp only [setOrder, ite_eq_right hi]; exact h.orders_isSome i
  · by_cases hi : i = o
    · simp [setOrder, hi] at hx; subst hx; exact hn
    · simp only [setOrder, ite_eq_right hi] at hx; exact h.lines_nodup i x hx
  · by_cases hi : i = o
    · simp [setOrder, hi] at hx; subst hx; exact hp
    · simp only [setOrder, ite_eq_right hi] at hx; exact h.lines_pos i x hx

theorem inv_step {st : State} (h : Inv st) (c : Cmd) : Inv (step st c).1 := by
  cases c with
  | product s => exact ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
  | receive s q =>
    simp only [step]
    by_cases hq : q = 0
    · simp [hq]; exact h
    · simp only [hq, ite_false, Bool.false_eq_true]
      refine ⟨h.1, h.2, h.3, h.4, h.5, fun k => ?_⟩
      have := h.6 k
      dsimp only; split <;> omega
  | order =>
    simp only [step]
    refine ⟨by have := h.1; dsimp only; omega, fun i => ?_, fun i x hx => ?_, fun i x hx => ?_,
      fun k => ?_, fun k => ?_⟩
    · dsimp only
      by_cases hi : i = st.next
      · subst hi; simp; have := h.1; omega
      · rw [ite_eq_right hi, h.orders_isSome]; omega
    · dsimp only at hx
      by_cases hi : i = st.next
      · rw [ite_eq_left hi] at hx; cases hx; simp
      · rw [ite_eq_right hi] at hx; exact h.lines_nodup i x hx
    · dsimp only at hx
      by_cases hi : i = st.next
      · rw [ite_eq_left hi] at hx; cases hx; simp
      · rw [ite_eq_right hi] at hx; exact h.lines_pos i x hx
    · dsimp only
      rw [placedDemand, ite_eq_left rfl, h.reserved_eq k,
        placedDemand_congr (f := st.orders)
          (g := fun i => if i = st.next then some ⟨[], .draft⟩ else st.orders i)
          (fun i hi => by rw [ite_eq_right (by omega)])]
      simp [placedOf]
    · exact h.reserved_le k
  | add o s q =>
    simp only [step]
    by_cases hq : q = 0
    · simp [hq]; exact h
    simp only [hq, ite_false]
    split
    · exact h
    · rename_i ord ho
      by_cases hk : st.known s = false
      · simp [hk]; exact h
      have hk' : st.known s = true := by simpa using hk
      simp only [hk', Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hd : ord.status ≠ .draft
      · rw [ite_eq_left hd]; exact h
      rw [ite_eq_right hd]
      have hd' : ord.status = .draft := by simpa using hd
      have ⟨a, b, c⟩ := inv_setOrder h ho (ord' := { ord with lines := addLine ord.lines s q })
        (nodup_addLine (h.lines_nodup o ord ho) s q) (pos_addLine (h.lines_pos o ord ho) (by omega))
      refine ⟨h.1, a, b, c, fun k => ?_, h.6⟩
      have e := placedDemand_update (f := st.orders) (k := k)
        (some { ord with lines := addLine ord.lines s q }) (lt_next_of_some h ho)
      rw [ho, placedOf_not_placed (by rw [hd']; decide),
        placedOf_not_placed (by simp [hd'])] at e
      simp only [setOrder]; rw [h.reserved_eq k]; omega
  | place o =>
    simp only [step]
    split
    · exact h
    · rename_i ord ho
      by_cases hd : ord.status ≠ .draft
      · rw [ite_eq_left hd]; exact h
      rw [ite_eq_right hd]
      have hd' : ord.status = .draft := by simpa using hd
      by_cases he : ord.lines = []
      · rw [ite_eq_left he]; exact h
      rw [ite_eq_right he]
      split
      · exact h
      · rename_i hs
        have ⟨a, b, c⟩ := inv_setOrder h ho (ord' := { ord with status := .placed })
          (h.lines_nodup o ord ho) (h.lines_pos o ord ho)
        refine ⟨h.1, a, b, c, fun k => ?_, fun k => ?_⟩
        · have e := placedDemand_update (f := st.orders) (k := k)
            (some { ord with status := .placed }) (lt_next_of_some h ho)
          rw [ho, placedOf_not_placed (by rw [hd']; decide), placedOf_placed rfl] at e
          simp only [setOrder]; rw [h.reserved_eq k]; simp at e ⊢; omega
        · simp only [setOrder]
          by_cases hz : demand ord.lines k = 0
          · rw [hz]; have := h.6 k; simp; omega
          · obtain ⟨l, hl, rfl⟩ := demand_pos_mem hz
            simp only [short, Option.map_eq_none_iff, List.find?_eq_none] at hs
            have := hs l hl
            simp at this; omega
  | ship o =>
    simp only [step]
    split
    · exact h
    · rename_i ord ho
      by_cases hd : ord.status ≠ .placed
      · rw [ite_eq_left hd]; exact h
      rw [ite_eq_right hd]
      have hd' : ord.status = .placed := by simpa using hd
      have ⟨a, b, c⟩ := inv_setOrder h ho (ord' := { ord with status := .shipped })
        (h.lines_nodup o ord ho) (h.lines_pos o ord ho)
      refine ⟨h.1, a, b, c, fun k => ?_, fun k => ?_⟩
      · have e := placedDemand_update (f := st.orders) (k := k)
          (some { ord with status := .shipped }) (lt_next_of_some h ho)
        rw [ho, placedOf_placed hd', placedOf_not_placed (by simp)] at e
        simp only [setOrder]; rw [h.reserved_eq k]; omega
      · have := h.6 k; simp only; omega
  | cancel o =>
    simp only [step]
    split
    · exact h
    · rename_i ord ho
      split
      · rename_i hd'
        have ⟨a, b, c⟩ := inv_setOrder h ho (ord' := { ord with status := .cancelled })
          (h.lines_nodup o ord ho) (h.lines_pos o ord ho)
        refine ⟨h.1, a, b, c, fun k => ?_, h.6⟩
        have e := placedDemand_update (f := st.orders) (k := k)
          (some { ord with status := .cancelled }) (lt_next_of_some h ho)
        rw [ho, placedOf_not_placed (by rw [hd']; decide), placedOf_not_placed (by simp)] at e
        simp only [setOrder]; rw [h.reserved_eq k]; omega
      · rename_i hd'
        have ⟨a, b, c⟩ := inv_setOrder h ho (ord' := { ord with status := .cancelled })
          (h.lines_nodup o ord ho) (h.lines_pos o ord ho)
        refine ⟨h.1, a, b, c, fun k => ?_, fun k => ?_⟩
        · have e := placedDemand_update (f := st.orders) (k := k)
            (some { ord with status := .cancelled }) (lt_next_of_some h ho)
          rw [ho, placedOf_placed hd', placedOf_not_placed (by simp)] at e
          simp only [setOrder]; rw [h.reserved_eq k]; omega
        · have := h.6 k; simp only [setOrder]; omega
      · exact h

theorem inv_run {st : State} (h : Inv st) (cmds : List Cmd) : Inv (run st cmds) := by
  induction cmds generalizing st with
  | nil => exact h
  | cons c cs ih => exact ih (inv_step h c)

theorem Reachable.inv {st : State} (h : Reachable st) : Inv st := by
  obtain ⟨cmds, rfl⟩ := h
  exact inv_run inv_init cmds

/-! ## The specification -/

/-! ### `run` and `State.init` -/

/-- `run` does no command on no commands. -/
theorem run_nil (st : State) : run st [] = st := rfl

/-- `run` does the commands one after the other, each on the state the one before left. -/
theorem run_cons (st : State) (c : Cmd) (cs : List Cmd) :
    run st (c :: cs) = run (step st c).1 cs := rfl

/-- `State.init` is the shop with nothing: no products, no stock, nothing reserved, no orders,
and the first order will be order 1. -/
theorem init_nothing :
    (∀ k, State.init.known k = false) ∧ (∀ k, State.init.stock k = 0) ∧
    (∀ k, State.init.reserved k = 0) ∧ (∀ i, State.init.orders i = none) ∧
    State.init.next = 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-! ### Errors -/

/-- When the reply is an error, the command changes nothing. -/
theorem error_changes_nothing (st : State) (c : Cmd) (why : String)
    (h : (step st c).2 = .error why) : (step st c).1 = st := by
  revert h
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all

/-- `receive` of a quantity of 0 is `bad command`, before any other error. -/
theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := by
  simp [step]

/-- `add` of a quantity of 0 is `bad command`, before any other error. -/
theorem add_zero (st : State) (o : Nat) (s : Sku) :
    step st (.add o s 0) = (st, .error "bad command") := by
  simp [step]

/-! ### Products -/

/-- `product SKU` answers `ok ""`, and makes the product known, changing nothing else, whether
it was known before or not. -/
theorem product_ok {st : State} (_h : Reachable st) (s : Sku) :
    (step st (.product s)).2 = .ok "" ∧
    (step st (.product s)).1.known s = true ∧
    (∀ k, k ≠ s → (step st (.product s)).1.known k = st.known k) ∧
    (step st (.product s)).1.stock = st.stock ∧
    (step st (.product s)).1.reserved = st.reserved ∧
    (step st (.product s)).1.orders = st.orders ∧
    (step st (.product s)).1.next = st.next := by
  refine ⟨rfl, by simp [step], fun k hk => by simp [step, hk], rfl, rfl, rfl, rfl⟩

/-- What `receive SKU QTY` is required to do with a SKU there is no product of: error
`no product SKU`, changing nothing. The implementation does not do it: see
`receive_requires_product_fails`. -/
def ReceiveRequiresProduct : Prop :=
  ∀ (st : State) (s : Sku) (q : Nat), Reachable st → q ≠ 0 → st.known s = false →
    step st (.receive s q) = (st, .error s!"no product {s}")

/-- The implementation violates `ReceiveRequiresProduct`: in the shop with nothing,
`receive APPLE 1` answers `ok ""` instead of `no product APPLE`. -/
theorem receive_requires_product_fails : ¬ ReceiveRequiresProduct := by
  intro h
  have := h State.init "APPLE" 1 ⟨[], rfl⟩ (by decide) rfl
  simp [step] at this

/-- `receive SKU QTY` of a known product, QTY > 0, answers `ok ""` and adds QTY to its stock,
changing nothing else. -/
theorem receive_ok {st : State} (_h : Reachable st) {s : Sku} {q : Nat} (hq : q ≠ 0)
    (_hk : st.known s = true) :
    (step st (.receive s q)).2 = .ok "" ∧
    (step st (.receive s q)).1.stock s = st.stock s + q ∧
    (∀ k, k ≠ s → (step st (.receive s q)).1.stock k = st.stock k) ∧
    (step st (.receive s q)).1.known = st.known ∧
    (step st (.receive s q)).1.reserved = st.reserved ∧
    (step st (.receive s q)).1.orders = st.orders ∧
    (step st (.receive s q)).1.next = st.next := by
  simp [step, hq]

/-- In every reachable state the reserved part of a product's stock is at most its stock. -/
theorem reserved_le_stock {st : State} (h : Reachable st) (k : Sku) :
    st.reserved k ≤ st.stock k :=
  h.inv.reserved_le k

/-- In every reachable state what is reserved of a SKU is exactly what the placed orders have
of it. -/
theorem reserved_eq_placed {st : State} (h : Reachable st) (k : Sku) :
    st.reserved k = placedDemand st.orders k st.next :=
  h.inv.reserved_eq k

/-! ### Orders -/

/-- `order` answers `order N`, with N the number of the new order, which is a draft with no
lines; it changes nothing else, but the number the next order gets, which is one more. -/
theorem order_ok {st : State} (_h : Reachable st) :
    (step st .order).2 = .ok s!"order {st.next}" ∧
    (step st .order).1.orders st.next = some ⟨[], .draft⟩ ∧
    (∀ i, i ≠ st.next → (step st .order).1.orders i = st.orders i) ∧
    (step st .order).1.next = st.next + 1 ∧
    (step st .order).1.known = st.known ∧
    (step st .order).1.stock = st.stock ∧
    (step st .order).1.reserved = st.reserved := by
  refine ⟨rfl, by simp [step], fun i hi => by simp [step, hi], rfl, rfl, rfl, rfl⟩

/-- In every reachable state the orders there are are exactly those numbered 1 to `next - 1`:
so `order` makes a new order, not one there was. -/
theorem orders_numbered {st : State} (h : Reachable st) (i : Nat) :
    (st.orders i).isSome = true ↔ 1 ≤ i ∧ i < st.next :=
  h.inv.orders_isSome i

theorem next_step (st : State) (c : Cmd) :
    (step st c).1.next = st.next + (if c = .order then 1 else 0) := by
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all [setOrder]

theorem next_run (st : State) (cmds : List Cmd) :
    (run st cmds).next = st.next + cmds.countP (fun c => decide (c = .order)) := by
  induction cmds generalizing st with
  | nil => simp [run]
  | cons c cs ih =>
    rw [run_cons, ih, next_step, List.countP_cons]
    by_cases hc : c = .order <;> simp [hc] <;> omega

/-- Orders are numbered 1, 2, 3...: after any commands from the shop with nothing, `order`
answers `order N` with N one more than the `order` commands there were. -/
theorem order_numbering (cmds : List Cmd) :
    (step (run State.init cmds) .order).2 =
      .ok s!"order {cmds.countP (fun c => decide (c = .order)) + 1}" := by
  have := next_run State.init cmds
  simp only [step]
  rw [this]
  simp [State.init, Nat.add_comm]

/-- In every reachable state an order has at most one line of each SKU, and none of 0. -/
theorem lines_distinct {st : State} (h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) :
    (ord.lines.map Prod.fst).Nodup ∧ ∀ l ∈ ord.lines, 0 < l.2 :=
  ⟨h.inv.lines_nodup o ord ho, h.inv.lines_pos o ord ho⟩

/-! ### `add` -/

/-- `add` to an order there is not: `no order N`. -/
theorem add_no_order {st : State} (_h : Reachable st) {o : Nat} {s : Sku} {q : Nat} (hq : q ≠ 0)
    (ho : st.orders o = none) :
    step st (.add o s q) = (st, .error s!"no order {o}") := by
  simp [step, hq, ho]

/-- `add` of a product there is not, to an order there is: `no product SKU`. -/
theorem add_no_product {st : State} (_h : Reachable st) {o : Nat} {s : Sku} {q : Nat}
    {ord : Order} (hq : q ≠ 0) (ho : st.orders o = some ord) (hk : st.known s = false) :
    step st (.add o s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, ho, hk]

/-- `add` of a known product to an order that is not a draft: `order N is STATUS`. -/
theorem add_not_draft {st : State} (_h : Reachable st) {o : Nat} {s : Sku} {q : Nat}
    {ord : Order} (hq : q ≠ 0) (ho : st.orders o = some ord) (hk : st.known s = true)
    (hd : ord.status ≠ .draft) :
    step st (.add o s q) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, hq, ho, hk, hd]

/-- `add ORDER SKU QTY` to a draft, of a known product, QTY > 0, answers `ok ""`: the order
gets a line more (or, if it has one of that SKU, that line has QTY more) and is still a draft;
nothing else changes. -/
theorem add_ok {st : State} (h : Reachable st) {o : Nat} {s : Sku} {q : Nat} {ord : Order}
    (hq : q ≠ 0) (ho : st.orders o = some ord) (hk : st.known s = true)
    (hd : ord.status = .draft) :
    (step st (.add o s q)).2 = .ok "" ∧
    (step st (.add o s q)).1.orders o = some ⟨withLine ord.lines s q, .draft⟩ ∧
    (∀ i, i ≠ o → (step st (.add o s q)).1.orders i = st.orders i) ∧
    (step st (.add o s q)).1.known = st.known ∧
    (step st (.add o s q)).1.stock = st.stock ∧
    (step st (.add o s q)).1.reserved = st.reserved ∧
    (step st (.add o s q)).1.next = st.next := by
  have hn := h.inv.lines_nodup o ord ho
  simp [step, hq, ho, hk, hd, setOrder]
  refine ⟨?_, fun i hi => by simp [hi]⟩
  rw [addLine_eq_withLine hn]

/-! ### `place` -/

/-- `place` of an order there is not: `no order N`. -/
theorem place_no_order {st : State} (_h : Reachable st) {o : Nat} (ho : st.orders o = none) :
    step st (.place o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `place` of an order that is not a draft: `order N is STATUS`. -/
theorem place_not_draft {st : State} (_h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status ≠ .draft) :
    step st (.place o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hd]

/-- `place` of a draft with no lines: `order N is empty`. -/
theorem place_empty {st : State} (_h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .draft) (he : ord.lines = []) :
    step st (.place o) = (st, .error s!"order {o} is empty") := by
  simp [step, ho, hd, he]

/-- `place` of a draft whose first line, in the order they were added, of which there is not
that many free is one of SKU: `not enough SKU`. -/
theorem place_not_enough {st : State} (h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .draft)
    {pre post : List (Sku × Nat)} {k : Sku} {q : Nat} (hl : ord.lines = pre ++ (k, q) :: post)
    (hk : free st k < q) (hpre : ∀ l ∈ pre, l.2 ≤ free st l.1) :
    step st (.place o) = (st, .error s!"not enough {k}") := by
  have hn := h.inv.lines_nodup o ord ho
  have hp := h.inv.lines_pos o ord ho
  have hne : ord.lines ≠ [] := by rw [hl]; simp
  have hs : short st ord.lines = some k := by
    have e := find?_first
      (p := fun l => decide (st.stock l.1 < st.reserved l.1 + demand ord.lines l.1))
      (pre := pre) (post := post) (x := (k, q)) ?_ ?_
    · rw [← hl] at e
      simp only [short, e]; rfl
    · intro y hy
      have hy' : y ∈ ord.lines := by rw [hl]; simp [hy]
      have := hp y hy'
      have := hpre y hy
      rw [demand_mem hn (q := y.2) (by simpa using hy')]
      simp [free] at *; omega
    · have hm : (k, q) ∈ ord.lines := by rw [hl]; simp
      have := hp _ hm
      rw [demand_mem hn hm]
      simp [free] at *; omega
  simp [step, ho, hd, hne, hs]

/-- `place ORDER` of a draft with lines, of each of which there is that many free, answers
`ok ""`: the order is placed, with the same lines, and what it has is reserved; nothing else
changes. -/
theorem place_ok {st : State} (h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .draft) (hne : ord.lines ≠ [])
    (hall : ∀ l ∈ ord.lines, l.2 ≤ free st l.1) :
    (step st (.place o)).2 = .ok "" ∧
    (step st (.place o)).1.orders o = some ⟨ord.lines, .placed⟩ ∧
    (∀ i, i ≠ o → (step st (.place o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.place o)).1.reserved k = st.reserved k + demand ord.lines k) ∧
    (step st (.place o)).1.stock = st.stock ∧
    (step st (.place o)).1.known = st.known ∧
    (step st (.place o)).1.next = st.next := by
  have hn := h.inv.lines_nodup o ord ho
  have hp := h.inv.lines_pos o ord ho
  have hs : short st ord.lines = none := by
    simp only [short, Option.map_eq_none_iff, List.find?_eq_none]
    intro l hl
    have := hp l hl
    have := hall l hl
    rw [demand_mem hn (q := l.2) (by simpa using hl)]
    simp [free] at *; omega
  simp [step, ho, hd, hne, hs, setOrder]
  exact fun i hi => by simp [hi]

/-! ### `ship` -/

/-- `ship` of an order there is not: `no order N`. -/
theorem ship_no_order {st : State} (_h : Reachable st) {o : Nat} (ho : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `ship` of an order that is not placed: `order N is STATUS`. -/
theorem ship_not_placed {st : State} (_h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hd]

/-- `ship ORDER` of a placed order answers `ok ""`: the order is shipped, with the same lines,
and what it has leaves the stock and is no longer reserved; nothing else changes. -/
theorem ship_ok {st : State} (h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .placed) :
    (step st (.ship o)).2 = .ok "" ∧
    (step st (.ship o)).1.orders o = some ⟨ord.lines, .shipped⟩ ∧
    (∀ i, i ≠ o → (step st (.ship o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.ship o)).1.stock k + demand ord.lines k = st.stock k) ∧
    (∀ k, (step st (.ship o)).1.reserved k + demand ord.lines k = st.reserved k) ∧
    (step st (.ship o)).1.known = st.known ∧
    (step st (.ship o)).1.next = st.next := by
  have hi := h.inv
  have hle : ∀ k, demand ord.lines k ≤ st.reserved k := fun k => by
    have := placedOf_le_placedDemand (f := st.orders) (k := k) (lt_next_of_some hi ho)
    rw [ho, placedOf_placed hd] at this
    rw [hi.reserved_eq k]; exact this
  simp [step, ho, hd, setOrder]
  refine ⟨fun i hi => by simp [hi], fun k => ?_, fun k => ?_⟩
  · have := hle k; have := hi.reserved_le k; omega
  · have := hle k; omega

/-! ### `cancel` -/

/-- `cancel` of an order there is not: `no order N`. -/
theorem cancel_no_order {st : State} (_h : Reachable st) {o : Nat} (ho : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `cancel` of an order that is neither a draft nor placed: `order N is STATUS`. -/
theorem cancel_closed {st : State} (_h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status ≠ .draft) (hp : ord.status ≠ .placed) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  obtain ⟨ls, s⟩ := ord
  cases s <;> simp_all [step]

/-- `cancel ORDER` of a draft answers `ok ""`: the order is cancelled, with the same lines;
nothing else changes. -/
theorem cancel_draft {st : State} (_h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .draft) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (step st (.cancel o)).1.reserved = st.reserved ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  simp [step, ho, hd, setOrder]
  exact fun i hi => by simp [hi]

/-- `cancel ORDER` of a placed order answers `ok ""`: the order is cancelled, with the same
lines, and its reservations end; nothing else changes. -/
theorem cancel_placed {st : State} (h : Reachable st) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) (hd : ord.status = .placed) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.cancel o)).1.reserved k + demand ord.lines k = st.reserved k) ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  have hi := h.inv
  have hle : ∀ k, demand ord.lines k ≤ st.reserved k := fun k => by
    have := placedOf_le_placedDemand (f := st.orders) (k := k) (lt_next_of_some hi ho)
    rw [ho, placedOf_placed hd] at this
    rw [hi.reserved_eq k]; exact this
  simp [step, ho, hd, setOrder]
  refine ⟨fun i hi => by simp [hi], fun k => ?_⟩
  have := hle k; omega

end Shop
