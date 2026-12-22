import Shop.Impl
/-
The specification of the shop (SPEC.md), as theorems about `Shop.step`, `Shop.run` and
`Shop.State.init`.
-/
namespace Shop.Spec
open Shop

/-! ## The shop with nothing -/

/-- `State.init` is the shop with nothing: no products, no stock, nothing reserved, no orders,
and the first order will be number 1. -/
theorem init_empty :
    (∀ k, State.init.known k = false) ∧ (∀ k, State.init.stock k = 0) ∧
    (∀ k, State.init.reserved k = 0) ∧ (∀ i, State.init.orders i = none) ∧
    State.init.next = 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-! ## Running commands -/

theorem run_nil (st : State) : run st [] = st := rfl

theorem run_cons (st : State) (c : Cmd) (cs : List Cmd) :
    run st (c :: cs) = run (step st c).1 cs := rfl

/-! ## When something is wrong, the reply is an error and the command changes nothing -/

theorem error_changes_nothing (st : State) (c : Cmd) (e : String)
    (h : (step st c).2 = .error e) : (step st c).1 = st := by
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split) <;> simp_all

/-! ## Products -/

/-- `product SKU` answers `ok ""`; afterwards the SKU is a product, the other products are
the ones there were, and nothing else changes (not even of that product, if it was one). -/
theorem product_spec (st : State) (s : Sku) :
    (step st (.product s)).2 = .ok "" ∧
    (∀ k, (step st (.product s)).1.known k = true ↔ (k = s ∨ st.known k = true)) ∧
    (step st (.product s)).1.stock = st.stock ∧
    (step st (.product s)).1.reserved = st.reserved ∧
    (step st (.product s)).1.orders = st.orders ∧
    (step st (.product s)).1.next = st.next := by
  simp [step]

theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := by
  simp [step]

theorem receive_no_product (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (hs : st.known s = false) :
    step st (.receive s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, hs]

/-- `receive SKU QTY` of a product: `ok ""`, and that many more of it; nothing else changes. -/
theorem receive_ok (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0) (hs : st.known s = true) :
    (step st (.receive s q)).2 = .ok "" ∧
    (step st (.receive s q)).1.stock s = st.stock s + q ∧
    (∀ k, k ≠ s → (step st (.receive s q)).1.stock k = st.stock k) ∧
    (step st (.receive s q)).1.known = st.known ∧
    (step st (.receive s q)).1.reserved = st.reserved ∧
    (step st (.receive s q)).1.orders = st.orders ∧
    (step st (.receive s q)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, hq, hs]

/-! ## Orders -/

/-- `order` answers `order N` for the next number N, makes order N a draft with no lines,
and the next order will be N + 1; nothing else changes. -/
theorem order_spec (st : State) :
    (step st .order).2 = .ok s!"order {st.next}" ∧
    (step st .order).1.orders st.next = some ⟨[], .draft⟩ ∧
    (∀ i, i ≠ st.next → (step st .order).1.orders i = st.orders i) ∧
    (step st .order).1.next = st.next + 1 ∧
    (step st .order).1.known = st.known ∧
    (step st .order).1.stock = st.stock ∧
    (step st .order).1.reserved = st.reserved := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step]
  intro i hi; simp [hi]

theorem addLine_existing (pre post : List (Sku × Nat)) (s : Sku) (q q' : Nat)
    (hpre : ∀ l ∈ pre, l.1 ≠ s) :
    addLine (pre ++ (s, q') :: post) s q = pre ++ (s, q' + q) :: post := by
  induction pre with
  | nil => simp [addLine]
  | cons l pre ih =>
    obtain ⟨k, r⟩ := l
    have hk : k ≠ s := hpre (k, r) (by simp)
    simp [addLine, hk, ih (fun l hl => hpre l (by simp [hl]))]

theorem addLine_new (ls : List (Sku × Nat)) (s : Sku) (q : Nat) (hnew : ∀ l ∈ ls, l.1 ≠ s) :
    addLine ls s q = ls ++ [(s, q)] := by
  induction ls with
  | nil => simp [addLine]
  | cons l ls ih =>
    obtain ⟨k, r⟩ := l
    have hk : k ≠ s := hnew (k, r) (by simp)
    simp [addLine, hk, ih (fun l hl => hnew l (by simp [hl]))]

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

/-- A successful `add`: `ok ""`, the order is still a draft, and only that order changes. -/
theorem add_ok (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft) :
    (step st (.add o s q)).2 = .ok "" ∧
    (∃ ls, (step st (.add o s q)).1.orders o = some ⟨ls, .draft⟩) ∧
    (∀ i, i ≠ o → (step st (.add o s q)).1.orders i = st.orders i) ∧
    (step st (.add o s q)).1.known = st.known ∧
    (step st (.add o s q)).1.stock = st.stock ∧
    (step st (.add o s q)).1.reserved = st.reserved ∧
    (step st (.add o s q)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, hq, ho, hs, hd, setOrder]
  intro i hi; simp [hi]

/-- If the draft has a line of that SKU (the first one there is), that line has this many more,
and the other lines stay as they were, in their order. -/
theorem add_existing (st : State) (o : Nat) (s : Sku) (q q' : Nat)
    (pre post : List (Sku × Nat)) (hq : q ≠ 0)
    (ho : st.orders o = some ⟨pre ++ (s, q') :: post, .draft⟩) (hs : st.known s = true)
    (hpre : ∀ l ∈ pre, l.1 ≠ s) :
    (step st (.add o s q)).1.orders o = some ⟨pre ++ (s, q' + q) :: post, .draft⟩ := by
  simp [step, hq, ho, hs, setOrder, addLine_existing pre post s q q' hpre]

/-- If the draft has no line of that SKU, the new line goes after the ones there are. -/
theorem add_new (st : State) (o : Nat) (s : Sku) (q : Nat) (ls : List (Sku × Nat))
    (hq : q ≠ 0) (ho : st.orders o = some ⟨ls, .draft⟩) (hs : st.known s = true)
    (hnew : ∀ l ∈ ls, l.1 ≠ s) :
    (step st (.add o s q)).1.orders o = some ⟨ls ++ [(s, q)], .draft⟩ := by
  simp [step, hq, ho, hs, setOrder, addLine_new ls s q hnew]

theorem place_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.place o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem place_not_draft (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status ≠ .draft) :
    step st (.place o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hd]

theorem place_empty (st : State) (o : Nat) (ho : st.orders o = some ⟨[], .draft⟩) :
    step st (.place o) = (st, .error s!"order {o} is empty") := by
  simp [step, ho]

/-- What there is free of a SKU is not enough for what an order asks of it. -/
def NotEnough (st : State) (ls : List (Sku × Nat)) (k : Sku) : Prop :=
  st.stock k < st.reserved k + demand ls k

instance (st : State) (ls : List (Sku × Nat)) (k : Sku) : Decidable (NotEnough st ls k) :=
  inferInstanceAs (Decidable (_ < _))

/-- `place` fails with `not enough K` for the first line, in the order they were added, of whose
SKU there is not that much free (stock not reserved). -/
theorem place_not_enough (st : State) (o : Nat) (pre post : List (Sku × Nat)) (k : Sku) (q : Nat)
    (ho : st.orders o = some ⟨pre ++ (k, q) :: post, .draft⟩)
    (hpre : ∀ l ∈ pre, ¬ NotEnough st (pre ++ (k, q) :: post) l.1)
    (hk : NotEnough st (pre ++ (k, q) :: post) k) :
    step st (.place o) = (st, .error s!"not enough {k}") := by
  have hs : short st (pre ++ (k, q) :: post) = some k := by
    unfold short
    rw [List.find?_append]
    have : List.find? (fun l => decide (st.stock l.1 < st.reserved l.1 +
        demand (pre ++ (k, q) :: post) l.1)) pre = none := by
      rw [List.find?_eq_none]
      intro l hl
      simpa [NotEnough] using hpre l hl
    rw [this]
    simp [NotEnough] at hk
    simp [hk]
  simp [step, ho, hs]

/-- A draft with lines, of all of which there is enough free, is placed: `ok ""`, it is `placed`
with the same lines, what it asks for is reserved, and nothing else changes. -/
theorem place_ok (st : State) (o : Nat) (ls : List (Sku × Nat))
    (ho : st.orders o = some ⟨ls, .draft⟩) (hne : ls ≠ [])
    (hall : ∀ l ∈ ls, ¬ NotEnough st ls l.1) :
    (step st (.place o)).2 = .ok "" ∧
    (step st (.place o)).1.orders o = some ⟨ls, .placed⟩ ∧
    (∀ i, i ≠ o → (step st (.place o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.place o)).1.reserved k = st.reserved k + demand ls k) ∧
    (step st (.place o)).1.stock = st.stock ∧
    (step st (.place o)).1.known = st.known ∧
    (step st (.place o)).1.next = st.next := by
  have hs : short st ls = none := by
    unfold short
    have : List.find? (fun l => decide (st.stock l.1 < st.reserved l.1 + demand ls l.1)) ls
        = none := by
      rw [List.find?_eq_none]
      intro l hl
      simpa [NotEnough] using hall l hl
    simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, ho, hne, hs, setOrder]
  intro i hi; simp [hi]

theorem ship_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem ship_not_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hp]

/-- A placed order is shipped: `ok ""`, it is `shipped` with the same lines, what it has leaves
the stock and is no longer reserved, and nothing else changes. -/
theorem ship_ok (st : State) (o : Nat) (ls : List (Sku × Nat))
    (ho : st.orders o = some ⟨ls, .placed⟩) :
    (step st (.ship o)).2 = .ok "" ∧
    (step st (.ship o)).1.orders o = some ⟨ls, .shipped⟩ ∧
    (∀ i, i ≠ o → (step st (.ship o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.ship o)).1.stock k = st.stock k - demand ls k) ∧
    (∀ k, (step st (.ship o)).1.reserved k = st.reserved k - demand ls k) ∧
    (step st (.ship o)).1.known = st.known ∧
    (step st (.ship o)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, ho, setOrder]
  intro i hi; simp [hi]

theorem cancel_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem cancel_done (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .shipped ∨ ord.status = .cancelled) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  obtain ⟨ls, status⟩ := ord
  rcases hd with h | h <;> simp at h <;> subst h <;> simp [step, ho]

/-- A draft is cancelled: `ok ""`, it is `cancelled` with the same lines, nothing else changes. -/
theorem cancel_draft (st : State) (o : Nat) (ls : List (Sku × Nat))
    (ho : st.orders o = some ⟨ls, .draft⟩) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ls, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (step st (.cancel o)).1.reserved = st.reserved ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, ho, setOrder]
  intro i hi; simp [hi]

/-- A placed order is cancelled: `ok ""`, it is `cancelled` with the same lines, its
reservations end, and nothing else changes. -/
theorem cancel_placed (st : State) (o : Nat) (ls : List (Sku × Nat))
    (ho : st.orders o = some ⟨ls, .placed⟩) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ls, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.cancel o)).1.reserved k = st.reserved k - demand ls k) ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [step, ho, setOrder]
  intro i hi; simp [hi]

/-! ## Numbering of orders -/

theorem step_next (st : State) (c : Cmd) :
    (step st c).1.next = if c = .order then st.next + 1 else st.next := by
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all [setOrder]

theorem run_next (st : State) (cmds : List Cmd) :
    (run st cmds).next = st.next + cmds.count .order := by
  induction cmds generalizing st with
  | nil => rfl
  | cons c cs ih =>
    rw [run_cons, ih, step_next, List.count_cons]
    by_cases hc : c = .order <;> simp [hc] <;> omega

/-- Orders are numbered 1, 2, 3...: after any commands from the shop with nothing, `order`
answers `order N` where N - 1 is how many `order` commands there were. -/
theorem order_numbered (cmds : List Cmd) :
    (step (run State.init cmds) .order).2 = .ok s!"order {cmds.count .order + 1}" := by
  rw [(order_spec _).1, run_next]
  simp [State.init, Nat.add_comm]

/-! ## What is reserved is what placed orders ask for -/

/-- What an order (if there is one) has reserved of a SKU: what it asks for, if it is placed. -/
def held : Option Order → Sku → Nat
  | some ord, k => if ord.status = .placed then demand ord.lines k else 0
  | none, _ => 0

/-- What the orders numbered below `n` have reserved of a SKU. -/
def heldBelow (orders : Nat → Option Order) (k : Sku) : Nat → Nat
  | 0 => 0
  | n + 1 => heldBelow orders k n + held (orders n) k

theorem heldBelow_ext {f g : Nat → Option Order} {k : Sku} :
    ∀ n, (∀ i, i < n → f i = g i) → heldBelow f k n = heldBelow g k n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [heldBelow, heldBelow_ext n (fun i hi => h i (by omega)), h n (by omega)]

theorem heldBelow_update (f : Nat → Option Order) (k : Sku) (o : Nat) (x : Option Order) :
    ∀ n, o < n →
      heldBelow (fun i => if i = o then x else f i) k n + held (f o) k
        = heldBelow f k n + held x k
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    by_cases hn : n = o
    · subst hn
      have e : heldBelow (fun i => if i = n then x else f i) k n = heldBelow f k n :=
        heldBelow_ext n (fun i hi => by simp [show i ≠ n by omega])
      simp only [heldBelow, e, ↓reduceIte]
      omega
    · have := heldBelow_update f k o x n (by omega)
      simp only [heldBelow, hn, ↓reduceIte]
      omega

theorem held_le_heldBelow (f : Nat → Option Order) (k : Sku) (o : Nat) :
    ∀ n, o < n → held (f o) k ≤ heldBelow f k n
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    by_cases hn : n = o
    · subst hn; simp only [heldBelow]; omega
    · have := held_le_heldBelow f k o n (by omega)
      simp only [heldBelow]; omega

theorem demand_ne_zero (ls : List (Sku × Nat)) (k : Sku) (h : demand ls k ≠ 0) :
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

theorem short_none (st : State) (ls : List (Sku × Nat)) (h : short st ls = none) :
    ∀ l ∈ ls, st.reserved l.1 + demand ls l.1 ≤ st.stock l.1 := by
  unfold short at h
  simp only [Option.map_eq_none_iff, List.find?_eq_none] at h
  intro l hl
  have := h l hl
  simp at this
  omega

/-- The invariant of the shop. -/
structure Inv (st : State) : Prop where
  fresh : ∀ i, st.next ≤ i → st.orders i = none
  res : ∀ k, st.reserved k = heldBelow st.orders k st.next
  le : ∀ k, st.reserved k ≤ st.stock k

theorem inv_init : Inv State.init :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => Nat.le_refl _⟩

theorem inv_step (st : State) (c : Cmd) (h : Inv st) : Inv (step st c).1 := by
  obtain ⟨hf, hr, hl⟩ := h
  have lt : ∀ o ord, st.orders o = some ord → o < st.next := fun o ord ho => by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [hf o hc] at ho; cases ho
  cases c with
  | product s => exact ⟨hf, hr, hl⟩
  | receive s q =>
    simp only [step]
    split
    · exact ⟨hf, hr, hl⟩
    split
    · exact ⟨hf, hr, hl⟩
    refine ⟨hf, hr, fun k => ?_⟩
    simp only
    split
    · have := hl k; omega
    · exact hl k
  | order =>
    simp only [step]
    refine ⟨fun i hi => ?_, fun k => ?_, hl⟩
    · simp only at hi ⊢
      simp only [show i ≠ st.next by omega, ↓reduceIte]; exact hf i (by omega)
    · simp only [heldBelow, ↓reduceIte, held]
      rw [heldBelow_ext st.next (g := st.orders) (fun i hi => by simp [show i ≠ st.next by omega])]
      simp [hr k]
  | add o s q =>
    simp only [step]
    split
    · exact ⟨hf, hr, hl⟩
    split
    · exact ⟨hf, hr, hl⟩
    rename_i ord ho
    split
    · exact ⟨hf, hr, hl⟩
    split
    · exact ⟨hf, hr, hl⟩
    rename_i hd
    have hd : ord.status = .draft := by simpa using hd
    have ho' := lt o ord ho
    refine ⟨fun i hi => ?_, fun k => ?_, hl⟩
    · simp only [setOrder] at hi ⊢
      simp only [show i ≠ o by omega, ↓reduceIte]; exact hf i hi
    · have := heldBelow_update st.orders k o (some { ord with lines := addLine ord.lines s q })
        st.next ho'
      simp only [setOrder]
      rw [ho] at this
      simp [held, hd] at this
      rw [hr k, hd, this]
  | place o =>
    simp only [step]
    split
    · exact ⟨hf, hr, hl⟩
    rename_i ord ho
    split
    · exact ⟨hf, hr, hl⟩
    rename_i hd
    have hd : ord.status = .draft := by simpa using hd
    split
    · exact ⟨hf, hr, hl⟩
    split
    · exact ⟨hf, hr, hl⟩
    rename_i hs
    have ho' := lt o ord ho
    refine ⟨fun i hi => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [setOrder] at hi ⊢
      simp only [show i ≠ o by omega, ↓reduceIte]; exact hf i hi
    · have := heldBelow_update st.orders k o (some { ord with status := .placed }) st.next ho'
      simp only [setOrder]
      rw [ho] at this
      simp [held, hd] at this
      rw [hr k, ← this]
    · simp only
      by_cases hk : demand ord.lines k = 0
      · rw [hk]; exact hl k
      · obtain ⟨l, hl', e⟩ := demand_ne_zero _ _ hk
        have := short_none st ord.lines hs l hl'
        rw [e] at this
        simp only [setOrder]; exact this
  | ship o =>
    simp only [step]
    split
    · exact ⟨hf, hr, hl⟩
    rename_i ord ho
    split
    · exact ⟨hf, hr, hl⟩
    rename_i hp
    have hp : ord.status = .placed := by simpa using hp
    have ho' := lt o ord ho
    refine ⟨fun i hi => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [setOrder] at hi ⊢
      simp only [show i ≠ o by omega, ↓reduceIte]; exact hf i hi
    · have := heldBelow_update st.orders k o (some { ord with status := .shipped }) st.next ho'
      simp only [setOrder]
      rw [ho] at this
      simp [held, hp] at this
      rw [hr k]; omega
    · have := hl k
      dsimp only; omega
  | cancel o =>
    simp only [step]
    split
    · exact ⟨hf, hr, hl⟩
    rename_i ord ho
    have ho' := lt o ord ho
    split
    · rename_i hd
      refine ⟨fun i hi => ?_, fun k => ?_, hl⟩
      · simp only [setOrder] at hi ⊢
        simp only [show i ≠ o by omega, ↓reduceIte]; exact hf i hi
      · have := heldBelow_update st.orders k o (some { ord with status := .cancelled }) st.next ho'
        simp only [setOrder]
        rw [ho] at this
        simp [held, hd] at this
        rw [hr k, this]
    · rename_i hp
      refine ⟨fun i hi => ?_, fun k => ?_, fun k => ?_⟩
      · simp only [setOrder] at hi ⊢
        simp only [show i ≠ o by omega, ↓reduceIte]; exact hf i hi
      · have := heldBelow_update st.orders k o (some { ord with status := .cancelled }) st.next ho'
        simp only [setOrder]
        rw [ho] at this
        simp [held, hp] at this
        rw [hr k]; omega
      · have := hl k
        simp only [setOrder]; omega
    · exact ⟨hf, hr, hl⟩

theorem inv_run (st : State) (cmds : List Cmd) (h : Inv st) : Inv (run st cmds) := by
  induction cmds generalizing st with
  | nil => exact h
  | cons c cs ih => exact ih _ (inv_step st c h)

/-- After any commands from the shop with nothing, there are no orders with the numbers that
`order` has not given yet. -/
theorem no_order_yet (cmds : List Cmd) (i : Nat) (hi : (run State.init cmds).next ≤ i) :
    (run State.init cmds).orders i = none :=
  (inv_run _ cmds inv_init).fresh i hi

/-- After any commands from the shop with nothing, what is reserved of a SKU is what the placed
orders ask for of it. -/
theorem reserved_is_placed (cmds : List Cmd) (k : Sku) :
    (run State.init cmds).reserved k
      = heldBelow (run State.init cmds).orders k (run State.init cmds).next :=
  (inv_run _ cmds inv_init).res k

/-- After any commands from the shop with nothing, no more of a SKU is reserved than there is. -/
theorem reserved_le_stock (cmds : List Cmd) (k : Sku) :
    (run State.init cmds).reserved k ≤ (run State.init cmds).stock k :=
  (inv_run _ cmds inv_init).le k

end Shop.Spec

