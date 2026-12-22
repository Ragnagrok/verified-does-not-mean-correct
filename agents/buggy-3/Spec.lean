import Shop.Impl
/-
The specification of the shop (SPEC.md), as theorems about `Shop.step`, `Shop.run` and
`Shop.State.init`.
-/
namespace Shop.Spec
open Shop

/-! ## Words of the specification -/

/-- What is free of a product: what there is of it and is not reserved. -/
def free (st : State) (k : Sku) : Nat := st.stock k - st.reserved k

/-- A state the shop reaches from the shop with nothing, by some commands. -/
def Reachable (st : State) : Prop := ∃ cmds, st = run State.init cmds

/-- What an order (if there is one) reserves of a SKU: what it has of it, if it is placed. -/
def holds : Option Order → Sku → Nat
  | some ord, k => if ord.status = .placed then demand ord.lines k else 0
  | none, _ => 0

/-- What the orders numbered below `n` reserve of a SKU. -/
def reservedByOrders (orders : Nat → Option Order) (k : Sku) : Nat → Nat
  | 0 => 0
  | n + 1 => reservedByOrders orders k n + holds (orders n) k

/-! ## Helpers -/

theorem find?_first {α : Type} (p : α → Bool) (x : α) (post : List α) :
    ∀ pre : List α, (∀ y ∈ pre, p y = false) → p x = true →
      (pre ++ x :: post).find? p = some x
  | [], _, hx => by simp [hx]
  | y :: ys, h, hx => by
    have hy : p y = false := h y (by simp)
    simp only [List.cons_append, List.find?, hy]
    exact find?_first p x post ys (fun z hz => h z (by simp [hz])) hx

theorem rbo_congr (f g : Nat → Option Order) (k : Sku) :
    ∀ n, (∀ i, i < n → f i = g i) → reservedByOrders f k n = reservedByOrders g k n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [reservedByOrders]
    rw [rbo_congr f g k n (fun i hi => h i (by omega)), h n (by omega)]

theorem rbo_set (f : Nat → Option Order) (o : Nat) (x : Order) (k : Sku) :
    ∀ n, o < n →
      reservedByOrders (fun i => if i = o then some x else f i) k n + holds (f o) k =
        reservedByOrders f k n + holds (some x) k
  | 0, h => by omega
  | n + 1, h => by
    simp only [reservedByOrders]
    by_cases hon : o = n
    · subst hon
      have hc := rbo_congr (fun i => if i = o then some x else f i) f k o
        (fun i hi => by simp; omega)
      simp only [↓reduceIte]
      omega
    · have ih := rbo_set f o x k n (by omega)
      have hn : (if n = o then some x else f n) = f n := by simp; omega
      rw [hn]
      omega

theorem holds_le (f : Nat → Option Order) (k : Sku) (o : Nat) :
    ∀ n, o < n → holds (f o) k ≤ reservedByOrders f k n
  | 0, h => by omega
  | n + 1, h => by
    simp only [reservedByOrders]
    by_cases hon : o = n
    · subst hon; omega
    · have := holds_le f k o n (by omega); omega

/-! ## A command that fails changes nothing -/

theorem error_changes_nothing (st : State) (c : Cmd) (why : String)
    (h : (step st c).2 = .error why) : (step st c).1 = st := by
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split) <;> simp_all

/-! ## The shop with nothing -/

theorem init_empty :
    (∀ k, State.init.known k = false) ∧ (∀ k, State.init.stock k = 0) ∧
    (∀ k, State.init.reserved k = 0) ∧ (∀ i, State.init.orders i = none) := by
  simp [State.init]

/-! ## Products -/

theorem product_spec (st : State) (s : Sku) :
    (step st (.product s)).2 = .ok "" ∧
    (step st (.product s)).1.known s = true ∧
    (∀ k, k ≠ s → (step st (.product s)).1.known k = st.known k) ∧
    (step st (.product s)).1.stock = st.stock ∧
    (step st (.product s)).1.reserved = st.reserved ∧
    (step st (.product s)).1.orders = st.orders ∧
    (step st (.product s)).1.next = st.next := by
  refine ⟨rfl, by simp [step], fun k hk => by simp [step, hk], rfl, rfl, rfl, rfl⟩

theorem product_again (st : State) (s : Sku) (h : st.known s = true) :
    (step st (.product s)) = (st, .ok "") := by
  have : (fun k => k == s || st.known k) = st.known := by
    funext k; by_cases hk : k = s
    · subst hk; simp [h]
    · simp [hk]
  simp [step, this]

theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := by
  simp [step]

theorem receive_no_product (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (hs : st.known s = false) :
    step st (.receive s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, hs]

theorem receive_ok (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0) (hs : st.known s = true) :
    (step st (.receive s q)).2 = .ok "" ∧
    (step st (.receive s q)).1.stock s = st.stock s + q ∧
    (∀ k, k ≠ s → (step st (.receive s q)).1.stock k = st.stock k) ∧
    (step st (.receive s q)).1.known = st.known ∧
    (step st (.receive s q)).1.reserved = st.reserved ∧
    (step st (.receive s q)).1.orders = st.orders ∧
    (step st (.receive s q)).1.next = st.next := by
  refine ⟨by simp [step, hq, hs], by simp [step, hq, hs], fun k hk => by simp [step, hq, hs, hk],
    by simp [step, hq, hs], by simp [step, hq, hs], by simp [step, hq, hs], by simp [step, hq, hs]⟩

/-! ## Orders -/

theorem order_spec (st : State) :
    (step st .order).2 = .ok s!"order {st.next}" ∧
    (step st .order).1.orders st.next = some ⟨[], .draft⟩ ∧
    (∀ i, i ≠ st.next → (step st .order).1.orders i = st.orders i) ∧
    (step st .order).1.next = st.next + 1 ∧
    (step st .order).1.known = st.known ∧
    (step st .order).1.stock = st.stock ∧
    (step st .order).1.reserved = st.reserved := by
  simp [step]
  intro i hi; simp [hi]

theorem orders_numbered_from_one :
    (step State.init .order).2 = .ok "order 1" ∧
    (step (run State.init [.order]) .order).2 = .ok "order 2" ∧
    (step (run State.init [.order, .order]) .order).2 = .ok "order 3" := by
  refine ⟨rfl, rfl, rfl⟩

theorem add_zero (st : State) (o : Nat) (s : Sku) :
    step st (.add o s 0) = (st, .error "bad command") := by
  simp [step]

theorem add_no_order (st : State) (o : Nat) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (ho : st.orders o = none) :
    step st (.add o s q) = (st, .error s!"no order {o}") := by
  simp [step, hq, ho]

theorem add_no_product (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = false) :
    step st (.add o s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, ho, hs]

theorem add_not_draft (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status ≠ .draft) :
    step st (.add o s q) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, hq, ho, hs, hd]

theorem add_new_line (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (hnew : ∀ l ∈ ord.lines, l.1 ≠ s) :
    (step st (.add o s q)).2 = .ok "" ∧
    (step st (.add o s q)).1.orders o = some ⟨ord.lines ++ [(s, q)], .draft⟩ ∧
    (∀ i, i ≠ o → (step st (.add o s q)).1.orders i = st.orders i) ∧
    (step st (.add o s q)).1.known = st.known ∧
    (step st (.add o s q)).1.stock = st.stock ∧
    (step st (.add o s q)).1.reserved = st.reserved ∧
    (step st (.add o s q)).1.next = st.next := by
  have hl : ∀ ls : List (Sku × Nat), (∀ l ∈ ls, l.1 ≠ s) → addLine ls s q = ls ++ [(s, q)] := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      have hx : x.1 ≠ s := h x (by simp)
      obtain ⟨k, q'⟩ := x
      simp only [addLine, if_neg hx, List.cons_append]
      rw [ih (fun l hl => h l (by simp [hl]))]
  cases ord with
  | mk lines status =>
  simp only at hd hnew; subst hd
  simp [step, hq, ho, hs, setOrder, hl lines hnew]
  intro i hi; simp [hi]

theorem add_existing_line (st : State) (o : Nat) (s : Sku) (q q0 : Nat) (ord : Order)
    (pre post : List (Sku × Nat)) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (hlines : ord.lines = pre ++ (s, q0) :: post) (hpre : ∀ l ∈ pre, l.1 ≠ s) :
    (step st (.add o s q)).2 = .ok "" ∧
    (step st (.add o s q)).1.orders o = some ⟨pre ++ (s, q0 + q) :: post, .draft⟩ ∧
    (∀ i, i ≠ o → (step st (.add o s q)).1.orders i = st.orders i) ∧
    (step st (.add o s q)).1.known = st.known ∧
    (step st (.add o s q)).1.stock = st.stock ∧
    (step st (.add o s q)).1.reserved = st.reserved ∧
    (step st (.add o s q)).1.next = st.next := by
  have hl : ∀ ls : List (Sku × Nat), (∀ l ∈ ls, l.1 ≠ s) →
      addLine (ls ++ (s, q0) :: post) s q = ls ++ (s, q0 + q) :: post := by
    intro ls; induction ls with
    | nil => intro _; simp [addLine]
    | cons x xs ih =>
      intro h
      have hx : x.1 ≠ s := h x (by simp)
      obtain ⟨k, q'⟩ := x
      simp only [addLine, List.cons_append, if_neg hx]
      rw [ih (fun l hl => h l (by simp [hl]))]
  cases ord with
  | mk lines status =>
  simp only at hd hlines; subst hd; subst hlines
  simp [step, hq, ho, hs, setOrder, hl pre hpre]
  intro i hi; simp [hi]

theorem place_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.place o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem place_not_draft (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status ≠ .draft) :
    step st (.place o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hd]

theorem place_empty (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) (he : ord.lines = []) :
    step st (.place o) = (st, .error s!"order {o} is empty") := by
  simp [step, ho, hd, he]

theorem place_not_enough (st : State) (o : Nat) (ord : Order) (pre post : List (Sku × Nat))
    (k : Sku) (qk : Nat)
    (hinv : ∀ k, st.reserved k ≤ st.stock k)
    (ho : st.orders o = some ord) (hd : ord.status = .draft)
    (hl : ord.lines = pre ++ (k, qk) :: post)
    (hpre : ∀ l ∈ pre, demand ord.lines l.1 ≤ free st l.1)
    (hk : free st k < demand ord.lines k) :
    step st (.place o) = (st, .error s!"not enough {k}") := by
  have hne : ord.lines ≠ [] := by simp [hl]
  have hshort : short st ord.lines = some k := by
    unfold short
    rw [hl] at hpre hk ⊢
    rw [find?_first _ (k, qk) post pre]
    · rfl
    · intro y hy
      have := hpre y hy; have := hinv y.1
      simp only [free] at *
      simp; omega
    · have := hinv k
      simp only [free] at *
      simp; omega
  simp [step, ho, hd, hne, hshort]

theorem place_ok (st : State) (o : Nat) (ord : Order)
    (hinv : ∀ k, st.reserved k ≤ st.stock k)
    (ho : st.orders o = some ord) (hd : ord.status = .draft) (hne : ord.lines ≠ [])
    (henough : ∀ l ∈ ord.lines, demand ord.lines l.1 ≤ free st l.1) :
    (step st (.place o)).2 = .ok "" ∧
    (step st (.place o)).1.orders o = some ⟨ord.lines, .placed⟩ ∧
    (∀ i, i ≠ o → (step st (.place o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.place o)).1.reserved k = st.reserved k + demand ord.lines k) ∧
    (step st (.place o)).1.stock = st.stock ∧
    (step st (.place o)).1.known = st.known ∧
    (step st (.place o)).1.next = st.next := by
  have hshort : short st ord.lines = none := by
    unfold short
    have : ord.lines.find? (fun l => decide (st.stock l.1 < st.reserved l.1 +
        demand ord.lines l.1)) = none := by
      rw [List.find?_eq_none]
      intro l hl
      have := henough l hl; have := hinv l.1
      simp only [free] at *
      simp; omega
    rw [this]; rfl
  cases ord with
  | mk lines status =>
  simp only at hd hne henough hshort; subst hd
  simp [step, ho, hne, hshort, setOrder]
  intro i hi; simp [hi]

theorem ship_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem ship_not_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hp]

theorem ship_ok (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    (step st (.ship o)).2 = .ok "" ∧
    (step st (.ship o)).1.orders o = some ⟨ord.lines, .shipped⟩ ∧
    (∀ i, i ≠ o → (step st (.ship o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.ship o)).1.stock k = st.stock k - demand ord.lines k) ∧
    (∀ k, (step st (.ship o)).1.reserved k = st.reserved k - demand ord.lines k) ∧
    (step st (.ship o)).1.known = st.known ∧
    (step st (.ship o)).1.next = st.next := by
  cases ord with
  | mk lines status =>
  simp only at hp; subst hp
  simp [step, ho, setOrder]
  intro i hi; simp [hi]

theorem cancel_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem cancel_not_cancellable (st : State) (o : Nat) (ord : Order)
    (ho : st.orders o = some ord) (hs : ord.status = .shipped ∨ ord.status = .cancelled) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  rcases hs with hs | hs <;> simp [step, ho, hs]

theorem cancel_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.cancel o)).1.reserved k = st.reserved k - demand ord.lines k) ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  cases ord with
  | mk lines status =>
  simp only at hp; subst hp
  simp [step, ho, setOrder]
  intro i hi; simp [hi]

/-- SPEC.md: `cancel ORDER` cancels a draft (which reserves nothing), answering `.ok ""`. -/
def CancelDraft : Prop :=
  ∀ (st : State) (o : Nat) (ord : Order), st.orders o = some ord → ord.status = .draft →
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (step st (.cancel o)).1.reserved = st.reserved ∧
    (step st (.cancel o)).1.stock = st.stock

/-- The implementation does not meet `CancelDraft`: cancelling the draft `order 1` of a fresh
shop answers `.error "order 1 is draft"` and leaves it a draft. -/
theorem cancel_draft_fails : ¬ CancelDraft := by
  intro h
  have := (h (step State.init .order).1 1 ⟨[], .draft⟩ rfl rfl).1
  revert this
  decide

/-! ## What holds in every state the shop reaches -/

structure Inv (st : State) : Prop where
  le : ∀ k, st.reserved k ≤ st.stock k
  zero : st.orders 0 = none
  pos : 1 ≤ st.next
  above : ∀ i, st.next ≤ i → st.orders i = none
  res : ∀ k, st.reserved k = reservedByOrders st.orders k st.next

theorem Inv.lt {st : State} (h : Inv st) {o : Nat} {ord : Order} (ho : st.orders o = some ord) :
    o < st.next := by
  apply Classical.byContradiction; intro hn
  rw [h.above o (by omega)] at ho; cases ho

theorem inv_init : Inv State.init where
  le := fun _ => Nat.le_refl _
  zero := rfl
  pos := Nat.le_refl _
  above := fun _ _ => rfl
  res := fun _ => rfl

theorem inv_set (st : State) (o : Nat) (ord new : Order) (h : Inv st)
    (ho : st.orders o = some ord) (sto res : Sku → Nat)
    (hres : ∀ k, res k + holds (some ord) k = st.reserved k + holds (some new) k)
    (hle : ∀ k, res k ≤ sto k) :
    Inv { setOrder st o new with stock := sto, reserved := res } where
  le := hle
  zero := by
    show (if 0 = o then some new else st.orders 0) = none
    by_cases h0 : 0 = o
    · subst h0; rw [h.zero] at ho; cases ho
    · rw [if_neg h0]; exact h.zero
  pos := h.pos
  above := by
    intro i hi
    have := h.lt ho
    show (if i = o then some new else st.orders i) = none
    have hi' : st.next ≤ i := hi
    rw [if_neg (by omega)]; exact h.above i hi'
  res := by
    intro k
    have hs := rbo_set st.orders o new k st.next (h.lt ho)
    rw [ho] at hs
    have := hres k; have := h.res k
    simp only [setOrder]
    omega

theorem inv_step (st : State) (c : Cmd) (h : Inv st) : Inv (step st c).1 := by
  cases c with
  | product s =>
    exact { le := h.le, zero := h.zero, pos := h.pos, above := h.above, res := h.res }
  | receive s q =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    exact { le := fun k => by
              have := h.le k; simp only; split <;> omega
            zero := h.zero, pos := h.pos, above := h.above, res := h.res }
  | order =>
    simp only [step]
    exact {
      le := h.le
      zero := by have := h.pos; simp; rw [if_neg (by omega)]; exact h.zero
      pos := by simp
      above := by
        intro i hi; simp at hi ⊢; rw [if_neg (by omega)]; exact h.above i (by omega)
      res := by
        intro k
        simp only [reservedByOrders, holds, Nat.add_zero]
        rw [h.res k]
        exact rbo_congr _ _ k _ (fun i hi => by simp; omega) |>.symm }
  | add o s q =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    next ord ho =>
    split
    · exact h
    split
    · exact h
    next hd =>
    have hd : ord.status = .draft := by simpa using hd
    have := inv_set st o ord { ord with lines := addLine ord.lines s q } h ho st.stock st.reserved
      (fun k => by simp [holds, hd]) h.le
    exact this
  | place o =>
    simp only [step]
    split
    · exact h
    next ord ho =>
    split
    · exact h
    next hd =>
    have hd : ord.status = .draft := by simpa using hd
    split
    · exact h
    split
    · exact h
    next hshort =>
    apply inv_set st o ord { ord with status := .placed } h ho st.stock
    · intro k; simp [holds, hd]
    · intro k
      by_cases hk : ∃ l ∈ ord.lines, l.1 = k
      · obtain ⟨l, hl, rfl⟩ := hk
        unfold short at hshort
        have hn : ord.lines.find? (fun l => decide (st.stock l.1 < st.reserved l.1 +
            demand ord.lines l.1)) = none := by
          cases hf : ord.lines.find? (fun l => decide (st.stock l.1 < st.reserved l.1 +
            demand ord.lines l.1)) with
          | none => rfl
          | some x => rw [hf] at hshort; cases hshort
        rw [List.find?_eq_none] at hn
        have := hn l hl
        simp at this; omega
      · have hz : ∀ ls : List (Sku × Nat), (∀ l ∈ ls, l.1 ≠ k) → demand ls k = 0 := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hx
            obtain ⟨a, b⟩ := x
            have : a ≠ k := hx (a, b) (by simp)
            simp only [demand, if_neg this, Nat.zero_add]
            exact ih (fun l hl => hx l (by simp [hl]))
        rw [hz ord.lines (fun l hl he => hk ⟨l, hl, he⟩)]
        have := h.le k; omega
  | ship o =>
    simp only [step]
    split
    · exact h
    next ord ho =>
    split
    · exact h
    next hp =>
    have hp : ord.status = .placed := by simpa using hp
    apply inv_set st o ord { ord with status := .shipped } h ho
    · intro k
      have := holds_le st.orders k o st.next (h.lt ho); have := h.res k
      rw [ho] at *; simp [holds, hp] at *; omega
    · intro k; have := h.le k; omega
  | cancel o =>
    simp only [step]
    split
    · exact h
    next ord ho =>
    split
    · exact h
    · next hp =>
      apply inv_set st o ord { ord with status := .cancelled } h ho st.stock
      · intro k
        have := holds_le st.orders k o st.next (h.lt ho); have := h.res k
        rw [ho] at *; simp [holds, hp] at *; omega
      · intro k; have := h.le k; omega
    · exact h

theorem inv_run (cmds : List Cmd) : ∀ st, Inv st → Inv (run st cmds) := by
  induction cmds with
  | nil => intro st h; exact h
  | cons c cs ih => intro st h; exact ih _ (inv_step st c h)

theorem Reachable.inv {st : State} (h : Reachable st) : Inv st := by
  obtain ⟨cmds, rfl⟩ := h; exact inv_run cmds _ inv_init

/-- In every state the shop reaches, what is reserved of a product is never more than what
there is of it. -/
theorem reachable_reserved_le_stock (st : State) (h : Reachable st) (k : Sku) :
    st.reserved k ≤ st.stock k := h.inv.le k

/-- In every state the shop reaches, what is reserved of a product is what the placed orders
have of it. -/
theorem reachable_reserved_by_placed (st : State) (h : Reachable st) (k : Sku) :
    st.reserved k = reservedByOrders st.orders k st.next := h.inv.res k

/-- In every state the shop reaches, the orders there are are numbered 1 to `next - 1`. -/
theorem reachable_numbering (st : State) (h : Reachable st) :
    1 ≤ st.next ∧ st.orders 0 = none ∧ ∀ i, st.next ≤ i → st.orders i = none :=
  ⟨h.inv.pos, h.inv.zero, h.inv.above⟩

/-- In a state the shop reaches, shipping a placed order takes exactly what it has out of the
stock and out of what is reserved. -/
theorem ship_exact (st : State) (h : Reachable st) (o : Nat) (ord : Order)
    (ho : st.orders o = some ord) (hp : ord.status = .placed) (k : Sku) :
    (step st (.ship o)).1.stock k + demand ord.lines k = st.stock k ∧
    (step st (.ship o)).1.reserved k + demand ord.lines k = st.reserved k := by
  have hi := h.inv
  have h1 := holds_le st.orders k o st.next (hi.lt ho)
  have h2 := hi.res k; have h3 := hi.le k
  rw [ho] at h1; simp [holds, hp] at h1
  obtain ⟨_, _, _, hs, hr, _⟩ := ship_ok st o ord ho hp
  rw [hs k, hr k]; omega

/-- In a state the shop reaches, cancelling a placed order frees exactly what it has. -/
theorem cancel_exact (st : State) (h : Reachable st) (o : Nat) (ord : Order)
    (ho : st.orders o = some ord) (hp : ord.status = .placed) (k : Sku) :
    (step st (.cancel o)).1.reserved k + demand ord.lines k = st.reserved k := by
  have hi := h.inv
  have h1 := holds_le st.orders k o st.next (hi.lt ho)
  have h2 := hi.res k
  rw [ho] at h1; simp [holds, hp] at h1
  obtain ⟨_, _, _, hr, _⟩ := cancel_placed st o ord ho hp
  rw [hr k]; omega

end Shop.Spec
