import Shop.Impl
/-
The specification of the shop (SPEC.md), as theorems about `Shop.step`, `Shop.run` and
`Shop.State.init`, each of them proved.
-/
namespace Shop
namespace Spec

/-! ## Running commands -/

/-- Running no commands changes nothing. -/
theorem run_nil (st : State) : run st [] = st := rfl

/-- Running commands runs the first one, and then the rest from the state it leaves. -/
theorem run_cons (st : State) (c : Cmd) (cs : List Cmd) :
    run st (c :: cs) = run (step st c).1 cs := rfl

/-- The shop with nothing: no products, no stock, nothing reserved, no orders, and the next
order is number 1. -/
theorem init_empty :
    (∀ k, State.init.known k = false) ∧ (∀ k, State.init.stock k = 0) ∧
    (∀ k, State.init.reserved k = 0) ∧ (∀ i, State.init.orders i = none) ∧
    State.init.next = 1 := by
  simp [State.init]

/-! ## Errors change nothing -/

/-- When the reply is an error, the command changes nothing. -/
theorem error_changes_nothing (st : State) (c : Cmd) (why : String) :
    (step st c).2 = .error why → (step st c).1 = st := by
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all

/-! ## Products -/

/-- `product SKU` answers `ok ""`, makes SKU a product, and changes nothing else (nor anything of
the product, if there was one already). -/
theorem product_ok (st : State) (s : Sku) :
    let r := step st (.product s)
    r.2 = .ok "" ∧ r.1.known s = true ∧ (∀ k, k ≠ s → r.1.known k = st.known k) ∧
    r.1.stock = st.stock ∧ r.1.reserved = st.reserved ∧ r.1.orders = st.orders ∧
    r.1.next = st.next := by
  simp [step] <;> intros <;> simp_all

/-- `receive SKU 0` is `bad command`. -/
theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := by
  simp [step]

/-- `receive SKU QTY` of an unknown SKU is `no product SKU`. -/
theorem receive_no_product (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (hs : st.known s = false) :
    step st (.receive s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, hs]

/-- `receive SKU QTY` of a product answers `ok ""`, adds QTY to its stock, and changes nothing
else. -/
theorem receive_ok (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0) (hs : st.known s = true) :
    let r := step st (.receive s q)
    r.2 = .ok "" ∧ r.1.stock s = st.stock s + q ∧ (∀ k, k ≠ s → r.1.stock k = st.stock k) ∧
    r.1.known = st.known ∧ r.1.reserved = st.reserved ∧ r.1.orders = st.orders ∧
    r.1.next = st.next := by
  simp [step, hq, hs] <;> intros <;> simp_all

/-! ## Orders -/

/-- `order` answers `order N`, for N the number of the next order, makes order N an empty draft,
and changes nothing else but the number of the next order, which is one more. -/
theorem order_ok (st : State) :
    let r := step st .order
    r.2 = .ok s!"order {st.next}" ∧ r.1.orders st.next = some ⟨[], .draft⟩ ∧
    (∀ i, i ≠ st.next → r.1.orders i = st.orders i) ∧ r.1.next = st.next + 1 ∧
    r.1.known = st.known ∧ r.1.stock = st.stock ∧ r.1.reserved = st.reserved := by
  simp [step] <;> intros <;> simp_all

/-- `add ORDER SKU 0` is `bad command`. -/
theorem add_zero (st : State) (o : Nat) (s : Sku) :
    step st (.add o s 0) = (st, .error "bad command") := by
  simp [step]

/-- `add ORDER SKU QTY` of an order there is not is `no order ORDER`. -/
theorem add_no_order (st : State) (o : Nat) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (ho : st.orders o = none) :
    step st (.add o s q) = (st, .error s!"no order {o}") := by
  simp [step, hq, ho]

/-- `add ORDER SKU QTY` of an order there is, and a SKU that is not a product, is
`no product SKU`. -/
theorem add_no_product (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = false) :
    step st (.add o s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, ho, hs]

/-- `add ORDER SKU QTY` of an order that is not a draft, and a product, is
`order ORDER is STATUS`. -/
theorem add_not_draft (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status ≠ .draft) :
    step st (.add o s q) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, hq, ho, hs, hd]

/-- `add ORDER SKU QTY` of a draft and a product answers `ok ""`, and changes nothing but that
order, which is still a draft. -/
theorem add_ok (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft) :
    let r := step st (.add o s q)
    r.2 = .ok "" ∧ (∃ ls, r.1.orders o = some ⟨ls, .draft⟩) ∧
    (∀ i, i ≠ o → r.1.orders i = st.orders i) ∧
    r.1.known = st.known ∧ r.1.stock = st.stock ∧ r.1.reserved = st.reserved ∧
    r.1.next = st.next := by
  simp [step, setOrder, hq, ho, hs, hd] <;> intros <;> simp_all

theorem addLine_new (ls : List (Sku × Nat)) (s : Sku) (q : Nat)
    (h : s ∉ ls.map (·.1)) : addLine ls s q = ls ++ [(s, q)] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [addLine, Ne.symm h.1, ih h.2]

theorem addLine_existing (pre post : List (Sku × Nat)) (s : Sku) (q q' : Nat)
    (h : s ∉ pre.map (·.1)) :
    addLine (pre ++ (s, q') :: post) s q = pre ++ (s, q' + q) :: post := by
  induction pre with
  | nil => simp [addLine]
  | cons l pre ih =>
    obtain ⟨k, q''⟩ := l
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [addLine, Ne.symm h.1, ih h.2]

/-- `add ORDER SKU QTY`, to a draft that has no line of SKU, of a product, puts a line of QTY
of SKU after its other lines. -/
theorem add_new_line (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (hn : s ∉ ord.lines.map (·.1)) :
    (step st (.add o s q)).1.orders o = some ⟨ord.lines ++ [(s, q)], .draft⟩ := by
  simp [step, hq, ho, hs, hd, setOrder, addLine_new _ _ _ hn]

/-- `add ORDER SKU QTY`, to a draft whose line of SKU has Q of it, of a product, makes that
line one of Q + QTY, in the same place, and changes no other line. -/
theorem add_existing_line (st : State) (o : Nat) (s : Sku) (q q' : Nat) (ord : Order)
    (pre post : List (Sku × Nat)) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (hl : ord.lines = pre ++ (s, q') :: post) (hn : s ∉ pre.map (·.1)) :
    (step st (.add o s q)).1.orders o = some ⟨pre ++ (s, q' + q) :: post, .draft⟩ := by
  simp [step, hq, ho, hs, hd, setOrder, hl, addLine_existing _ _ _ _ _ hn]

/-- `place ORDER` of an order there is not is `no order ORDER`. -/
theorem place_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.place o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `place ORDER` of an order that is not a draft is `order ORDER is STATUS`. -/
theorem place_not_draft (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status ≠ .draft) :
    step st (.place o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hd]

/-- `place ORDER` of a draft with no lines is `order ORDER is empty`. -/
theorem place_empty (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) (he : ord.lines = []) :
    step st (.place o) = (st, .error s!"order {o} is empty") := by
  simp [step, ho, hd, he]

/-- There are enough free of SKU for lines `ls` when what is reserved of it and what `ls` ask
for of it are no more than its stock. -/
def Enough (st : State) (ls : List (Sku × Nat)) (k : Sku) : Prop :=
  st.reserved k + demand ls k ≤ st.stock k

theorem find?_first {α} (p : α → Bool) (pre post : List α) (x : α)
    (hpre : ∀ y ∈ pre, p y = false) (hx : p x = true) :
    (pre ++ x :: post).find? p = some x := by
  induction pre with
  | nil => rw [List.nil_append, List.find?_cons, hx]
  | cons y pre ih =>
    have hy := hpre y (by simp)
    rw [List.cons_append, List.find?_cons, hy]
    exact ih (fun z hz => hpre z (by simp [hz]))

/-- `place ORDER` of a draft with lines is `not enough SKU`, for SKU that of the first of its
lines of which there are not enough free. -/
theorem place_not_enough (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) (pre post : List (Sku × Nat)) (k : Sku) (q : Nat)
    (hl : ord.lines = pre ++ (k, q) :: post) (hpre : ∀ l ∈ pre, Enough st ord.lines l.1)
    (hk : ¬ Enough st ord.lines k) :
    step st (.place o) = (st, .error s!"not enough {k}") := by
  have hne : ord.lines ≠ [] := by simp [hl]
  have hs : short st ord.lines = some k := by
    unfold short
    rw [hl, find?_first _ pre post (k, q)]
    · rfl
    · intro y hy
      have := hpre y hy
      simp only [Enough] at this
      rw [← hl]; simp; omega
    · simp only [Enough] at hk
      rw [← hl]; simp; omega
  simp [step, ho, hd, hne, hs]

/-- `place ORDER` of a draft with lines, of each of which there are enough free, answers
`ok ""`, makes the order placed, with the same lines, reserves what its lines ask for, and
changes nothing else. -/
theorem place_ok (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) (hne : ord.lines ≠ [])
    (henough : ∀ l ∈ ord.lines, Enough st ord.lines l.1) :
    let r := step st (.place o)
    r.2 = .ok "" ∧ r.1.orders o = some ⟨ord.lines, .placed⟩ ∧
    (∀ i, i ≠ o → r.1.orders i = st.orders i) ∧
    (∀ k, r.1.reserved k = st.reserved k + demand ord.lines k) ∧
    r.1.known = st.known ∧ r.1.stock = st.stock ∧ r.1.next = st.next := by
  have hs : short st ord.lines = none := by
    unfold short
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro l hl
    have := henough l hl
    simp only [Enough] at this
    simp; omega
  simp [step, setOrder, ho, hd, hne, hs] <;> intros <;> simp_all

/-- `ship ORDER` of an order there is not is `no order ORDER`. -/
theorem ship_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `ship ORDER` of an order that is not placed is `order ORDER is STATUS`. -/
theorem ship_not_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hp]

/-- `ship ORDER` of a placed order answers `ok ""`, makes it shipped, with the same lines,
takes what its lines ask for out of the stock and out of what is reserved, and changes nothing
else. -/
theorem ship_ok (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    let r := step st (.ship o)
    r.2 = .ok "" ∧ r.1.orders o = some ⟨ord.lines, .shipped⟩ ∧
    (∀ i, i ≠ o → r.1.orders i = st.orders i) ∧
    (∀ k, r.1.stock k = st.stock k - demand ord.lines k) ∧
    (∀ k, r.1.reserved k = st.reserved k - demand ord.lines k) ∧
    r.1.known = st.known ∧ r.1.next = st.next := by
  simp [step, setOrder, ho, hp] <;> intros <;> simp_all

/-- `cancel ORDER` of an order there is not is `no order ORDER`. -/
theorem cancel_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

/-- `cancel ORDER` of an order that is shipped or cancelled is `order ORDER is STATUS`. -/
theorem cancel_not_open (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hs : ord.status = .shipped ∨ ord.status = .cancelled) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  rcases hs with hs | hs <;> simp [step, ho, hs]

/-- `cancel ORDER` of a draft answers `ok ""`, makes it cancelled, with the same lines, and
changes nothing else. -/
theorem cancel_draft (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) :
    let r := step st (.cancel o)
    r.2 = .ok "" ∧ r.1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → r.1.orders i = st.orders i) ∧
    r.1.known = st.known ∧ r.1.stock = st.stock ∧ r.1.reserved = st.reserved ∧
    r.1.next = st.next := by
  simp [step, setOrder, ho, hd] <;> intros <;> simp_all

/-- `cancel ORDER` of a placed order answers `ok ""`, makes it cancelled, with the same lines,
ends what it reserved, and changes nothing else. -/
theorem cancel_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    let r := step st (.cancel o)
    r.2 = .ok "" ∧ r.1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → r.1.orders i = st.orders i) ∧
    (∀ k, r.1.reserved k = st.reserved k - demand ord.lines k) ∧
    r.1.known = st.known ∧ r.1.stock = st.stock ∧ r.1.next = st.next := by
  simp [step, setOrder, ho, hp] <;> intros <;> simp_all

/-! ## What every command keeps, from the shop with nothing -/

theorem step_next (st : State) (c : Cmd) :
    (step st c).1.next = st.next + (if c = .order then 1 else 0) := by
  cases c <;> simp only [reduceCtorEq, ite_false, ite_true, Nat.add_zero] <;> simp only [step] <;> (repeat' split) <;> simp [setOrder]

theorem run_next (st : State) (cmds : List Cmd) :
    (run st cmds).next = st.next + cmds.count .order := by
  induction cmds generalizing st with
  | nil => rfl
  | cons c cs ih =>
    rw [run_cons, ih, step_next, List.count_cons]
    by_cases h : c = .order <;> simp [h] <;> omega

/-- Orders are numbered 1, 2, 3...: after any commands from the shop with nothing, `order`
answers `order N`, for N one more than the number of `order` commands there were. -/
theorem order_numbering (cmds : List Cmd) :
    (step (run State.init cmds) .order).2 = .ok s!"order {cmds.count .order + 1}" := by
  rw [(order_ok _).1, run_next]
  simp [State.init, Nat.add_comm]

theorem step_fresh (st : State) (c : Cmd) (h : ∀ i, st.next ≤ i → st.orders i = none) :
    ∀ i, (step st c).1.next ≤ i → (step st c).1.orders i = none := by
  intro i hi
  rw [step_next] at hi
  cases c <;> simp only [step] at hi ⊢ <;> (repeat' split) <;>
    simp_all [setOrder] <;> (try split) <;> (try simp_all) <;> (try omega)
  all_goals first
    | exact h i (by omega)
    | (intro e; subst e; have := h _ hi; simp_all)

/-- After any commands from the shop with nothing, there is no order numbered from the next
number on, so a new order is never one there was. -/
theorem fresh_orders (cmds : List Cmd) :
    ∀ i, (run State.init cmds).next ≤ i → (run State.init cmds).orders i = none := by
  suffices ∀ st, (∀ i, st.next ≤ i → st.orders i = none) →
      ∀ i, (run st cmds).next ≤ i → (run st cmds).orders i = none from
    this _ (by simp [State.init])
  induction cmds with
  | nil => exact fun st h => h
  | cons c cs ih => exact fun st h => ih _ (step_fresh st c h)

theorem demand_pos (ls : List (Sku × Nat)) (k : Sku) (h : demand ls k ≠ 0) :
    ∃ l ∈ ls, l.1 = k := by
  induction ls with
  | nil => simp [demand] at h
  | cons l ls ih =>
    obtain ⟨k', q⟩ := l
    by_cases hk : k' = k
    · exact ⟨(k', q), by simp, hk⟩
    · simp [demand, hk] at h
      obtain ⟨l, hl, e⟩ := ih h
      exact ⟨l, by simp [hl], e⟩

theorem short_none_enough (st : State) (ls : List (Sku × Nat)) (hs : short st ls = none)
    (h : ∀ k, st.reserved k ≤ st.stock k) (k : Sku) :
    st.reserved k + demand ls k ≤ st.stock k := by
  have hk := h k
  by_cases hd : demand ls k = 0
  · omega
  · obtain ⟨l, hl, e⟩ := demand_pos _ _ hd
    unfold short at hs
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hs
    have := hs l hl
    subst e
    simp at this
    omega

theorem step_reserved_le (st : State) (c : Cmd) (h : ∀ k, st.reserved k ≤ st.stock k) :
    ∀ k, (step st c).1.reserved k ≤ (step st c).1.stock k := by
  intro k
  have hk := h k
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all [setOrder] <;> (try split) <;>
    (try simp_all) <;> (try omega)
  all_goals first
    | exact Nat.le_trans (h _) (Nat.le_add_right _ _)
    | (have := h k; omega)
    | exact short_none_enough _ _ ‹_› h k

/-- After any commands from the shop with nothing, no more of a product is reserved than there
is of it. -/
theorem reserved_le_stock (cmds : List Cmd) (k : Sku) :
    (run State.init cmds).reserved k ≤ (run State.init cmds).stock k := by
  suffices ∀ st, (∀ k, st.reserved k ≤ st.stock k) →
      ∀ k, (run st cmds).reserved k ≤ (run st cmds).stock k from
    this _ (by simp [State.init]) k
  induction cmds with
  | nil => exact fun st h => h
  | cons c cs ih => exact fun st h => ih _ (step_reserved_le st c h)

end Spec
end Shop
