import Shop.Impl

namespace Shop.Spec
open Shop

/-! ## Every command -/

theorem error_changes_nothing (st : State) (c : Cmd) (why : String)
    (h : (step st c).2 = .error why) : (step st c).1 = st := by
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split) <;> simp_all

theorem success_answers_empty (st : State) (c : Cmd) (hc : c ≠ .order) (out : String)
    (h : (step st c).2 = .ok out) : out = "" := by
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split at h) <;> simp_all

theorem run_nil (st : State) : run st [] = st := rfl

theorem run_cons (st : State) (c : Cmd) (cs : List Cmd) :
    run st (c :: cs) = run (step st c).1 cs := rfl

theorem init_empty (k : Sku) (i : Nat) :
    State.init.known k = false ∧ State.init.stock k = 0 ∧ State.init.reserved k = 0 ∧
    State.init.orders i = none := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Products -/

theorem product_new (st : State) (s : Sku) :
    (step st (.product s)).2 = .ok "" ∧
    (step st (.product s)).1.known s = true ∧
    (∀ k, k ≠ s → (step st (.product s)).1.known k = st.known k) ∧
    (step st (.product s)).1.stock = st.stock ∧
    (step st (.product s)).1.reserved = st.reserved ∧
    (step st (.product s)).1.orders = st.orders ∧
    (step st (.product s)).1.next = st.next := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [step]
  · intro k hk; simp [step, hk]

theorem product_again (st : State) (s : Sku) (h : st.known s = true) :
    step st (.product s) = (st, .ok "") := by
  simp only [step, Prod.mk.injEq, and_true]
  cases st; simp only [State.mk.injEq, and_true]
  funext k; by_cases hk : k = s <;> simp_all

theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := rfl

theorem receive_unknown (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (h : st.known s = false) :
    step st (.receive s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, h]

theorem receive_ok (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0) (h : st.known s = true) :
    (step st (.receive s q)).2 = .ok "" ∧
    (step st (.receive s q)).1.stock s = st.stock s + q ∧
    (∀ k, k ≠ s → (step st (.receive s q)).1.stock k = st.stock k) ∧
    (step st (.receive s q)).1.known = st.known ∧
    (step st (.receive s q)).1.reserved = st.reserved ∧
    (step st (.receive s q)).1.orders = st.orders ∧
    (step st (.receive s q)).1.next = st.next := by
  simp only [step, hq, h]
  refine ⟨rfl, by simp, fun k hk => by simp [hk], rfl, rfl, rfl, rfl⟩

/-! ## Orders -/

theorem order_new (st : State) :
    (step st .order).2 = .ok s!"order {st.next}" ∧
    (step st .order).1.orders st.next = some ⟨[], .draft⟩ ∧
    (∀ i, i ≠ st.next → (step st .order).1.orders i = st.orders i) ∧
    (step st .order).1.next = st.next + 1 ∧
    (step st .order).1.known = st.known ∧
    (step st .order).1.stock = st.stock ∧
    (step st .order).1.reserved = st.reserved := by
  refine ⟨rfl, by simp [step], fun i hi => by simp [step, hi], rfl, rfl, rfl, rfl⟩

theorem next_only_by_order (st : State) (c : Cmd) (hc : c ≠ .order) :
    (step st c).1.next = st.next := by
  cases c <;> simp only [step] at hc ⊢ <;> (repeat' split) <;> simp_all [setOrder]

theorem add_zero (st : State) (o : Nat) (s : Sku) :
    step st (.add o s 0) = (st, .error "bad command") := rfl

theorem add_no_order (st : State) (o : Nat) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (h : st.orders o = none) :
    step st (.add o s q) = (st, .error s!"no order {o}") := by
  simp [step, hq, h]

theorem add_unknown (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (h : st.orders o = some ord) (hs : st.known s = false) :
    step st (.add o s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, h, hs]

theorem add_not_draft (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (h : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status ≠ .draft) :
    step st (.add o s q) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, hq, h, hs, hd]

private theorem addLine_new (ls : List (Sku × Nat)) (s : Sku) (q : Nat)
    (h : s ∉ ls.map Prod.fst) : addLine ls s q = ls ++ [(s, q)] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [addLine, Ne.symm h.1, ih h.2]

private theorem addLine_more (pre post : List (Sku × Nat)) (s : Sku) (q q' : Nat)
    (h : s ∉ pre.map Prod.fst) :
    addLine (pre ++ (s, q') :: post) s q = pre ++ (s, q' + q) :: post := by
  induction pre with
  | nil => simp [addLine]
  | cons l ls ih =>
    obtain ⟨k, q''⟩ := l
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [addLine, Ne.symm h.1, ih h.2]

/-- What a successful `add` leaves: the order is still a draft with the lines `lines'`, and nothing
else changes. -/
def AddOk (st st' : State) (o : Nat) (lines' : List (Sku × Nat)) : Prop :=
  st'.orders o = some ⟨lines', .draft⟩ ∧
  (∀ i, i ≠ o → st'.orders i = st.orders i) ∧
  st'.known = st.known ∧ st'.stock = st.stock ∧ st'.reserved = st.reserved ∧ st'.next = st.next

private theorem add_ok_aux (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (h : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft) :
    (step st (.add o s q)).2 = .ok "" ∧
    AddOk st (step st (.add o s q)).1 o (addLine ord.lines s q) := by
  obtain ⟨ls, stt⟩ := ord
  simp only at hd; subst hd
  simp only [step, hq, h, hs, AddOk, setOrder]
  refine ⟨by simp, by simp, fun i hi => by simp [hi], rfl, rfl, rfl, rfl⟩

theorem add_new_line (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (h : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (hnew : s ∉ ord.lines.map Prod.fst) :
    (step st (.add o s q)).2 = .ok "" ∧
    AddOk st (step st (.add o s q)).1 o (ord.lines ++ [(s, q)]) := by
  have := add_ok_aux st o s q ord hq h hs hd
  rwa [addLine_new _ _ _ hnew] at this

theorem add_more_of_line (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (h : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft)
    (pre post : List (Sku × Nat)) (q' : Nat) (hl : ord.lines = pre ++ (s, q') :: post)
    (hpre : s ∉ pre.map Prod.fst) :
    (step st (.add o s q)).2 = .ok "" ∧
    AddOk st (step st (.add o s q)).1 o (pre ++ (s, q' + q) :: post) := by
  have := add_ok_aux st o s q ord hq h hs hd
  rwa [hl, addLine_more _ _ _ _ _ hpre] at this

theorem place_no_order (st : State) (o : Nat) (h : st.orders o = none) :
    step st (.place o) = (st, .error s!"no order {o}") := by
  simp [step, h]

theorem place_not_draft (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hd : ord.status ≠ .draft) :
    step st (.place o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, h, hd]

theorem place_empty (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hd : ord.status = .draft) (he : ord.lines = []) :
    step st (.place o) = (st, .error s!"order {o} is empty") := by
  simp [step, h, hd, he]

/-- There are fewer free (in stock and not reserved) of `k` than `n`. -/
def NotEnough (st : State) (k : Sku) (n : Nat) : Prop := st.stock k < st.reserved k + n

private theorem find_first {α} (p : α → Bool) (ls pre post : List α) (l : α)
    (hl : ls = pre ++ l :: post) (hpre : ∀ x ∈ pre, ¬ p x = true) (hp : p l = true) :
    ls.find? p = some l := by
  subst hl; rw [List.find?_append, List.find?_eq_none.mpr hpre]; simp [hp]

theorem place_not_enough (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hd : ord.status = .draft) (pre post : List (Sku × Nat)) (l : Sku × Nat)
    (hl : ord.lines = pre ++ l :: post)
    (hpre : ∀ m ∈ pre, ¬ NotEnough st m.1 (demand ord.lines m.1))
    (hshort : NotEnough st l.1 (demand ord.lines l.1)) :
    step st (.place o) = (st, .error s!"not enough {l.1}") := by
  have hne : ord.lines ≠ [] := by simp [hl]
  have hf : short st ord.lines = some l.1 := by
    unfold short
    rw [find_first _ _ pre post l hl (fun x hx => by simpa [NotEnough] using hpre x hx)
      (by simpa [NotEnough] using hshort)]
    rfl
  simp [step, h, hd, hne, hf]

theorem place_ok (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hd : ord.status = .draft) (hne : ord.lines ≠ [])
    (henough : ∀ m ∈ ord.lines, ¬ NotEnough st m.1 (demand ord.lines m.1)) :
    (step st (.place o)).2 = .ok "" ∧
    (step st (.place o)).1.orders o = some ⟨ord.lines, .placed⟩ ∧
    (∀ i, i ≠ o → (step st (.place o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.place o)).1.reserved k = st.reserved k + demand ord.lines k) ∧
    (step st (.place o)).1.stock = st.stock ∧
    (step st (.place o)).1.known = st.known ∧
    (step st (.place o)).1.next = st.next := by
  have hf : short st ord.lines = none := by
    unfold short
    rw [List.find?_eq_none.mpr (fun x hx => by simpa [NotEnough] using henough x hx)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro i hi) <;> simp [step, setOrder, *]

theorem ship_no_order (st : State) (o : Nat) (h : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, h]

theorem ship_not_placed (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hp : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, h, hp]

theorem ship_ok (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hp : ord.status = .placed) :
    (step st (.ship o)).2 = .ok "" ∧
    (step st (.ship o)).1.orders o = some ⟨ord.lines, .shipped⟩ ∧
    (∀ i, i ≠ o → (step st (.ship o)).1.orders i = st.orders i) ∧
    (∀ k, (step st (.ship o)).1.stock k = st.stock k - demand ord.lines k) ∧
    (∀ k, (step st (.ship o)).1.reserved k = st.reserved k - demand ord.lines k) ∧
    (step st (.ship o)).1.known = st.known ∧
    (step st (.ship o)).1.next = st.next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro i hi) <;> simp [step, setOrder, *]

theorem cancel_no_order (st : State) (o : Nat) (h : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, h]

theorem cancel_done (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hs : ord.status = .shipped ∨ ord.status = .cancelled) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  obtain ⟨ls, stt⟩ := ord
  rcases hs with hs | hs <;> simp only at hs <;> subst hs <;> simp [step, h]

theorem cancel_draft (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hd : ord.status = .draft) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (step st (.cancel o)).1.reserved = st.reserved ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  obtain ⟨ls, stt⟩ := ord
  simp only at hd; subst hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro i hi) <;> simp [step, setOrder, *]

theorem cancel_placed (st : State) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (hp : ord.status = .placed) :
    (step st (.cancel o)).2 = .ok "" ∧
    (step st (.cancel o)).1.orders o = some ⟨ord.lines, .cancelled⟩ ∧
    (∀ i, i ≠ o → (step st (.cancel o)).1.orders i = st.orders i) ∧
    (step st (.cancel o)).1.stock = st.stock ∧
    (∀ k, (step st (.cancel o)).1.reserved k = st.reserved k - demand ord.lines k) ∧
    (step st (.cancel o)).1.known = st.known ∧
    (step st (.cancel o)).1.next = st.next := by
  obtain ⟨ls, stt⟩ := ord
  simp only at hp; subst hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro i hi) <;> simp [step, setOrder, *]

/-! ## What every reachable shop is -/

/-- What an order reserves of a SKU: what it asks for, if it is placed. -/
def placedDemand : Option Order → Sku → Nat
  | some ⟨ls, .placed⟩, k => demand ls k
  | _, _ => 0

/-- What the orders numbered below `n` reserve of `k`. -/
def reservedBy (os : Nat → Option Order) (k : Sku) : Nat → Nat
  | 0 => 0
  | n + 1 => reservedBy os k n + placedDemand (os n) k

/-- A shop that some commands lead to from `State.init`. -/
def Reachable (st : State) : Prop := ∃ cmds, st = run State.init cmds

structure Inv (st : State) : Prop where
  one_le : 1 ≤ st.next
  zero : st.orders 0 = none
  fresh : ∀ i, st.next ≤ i → st.orders i = none
  present : ∀ i, 1 ≤ i → i < st.next → st.orders i ≠ none
  resv : ∀ k, st.reserved k = reservedBy st.orders k st.next
  le : ∀ k, st.reserved k ≤ st.stock k
  unknown : ∀ k, st.known k = false → st.stock k = 0
  lines : ∀ i ord, st.orders i = some ord →
    (ord.lines.map Prod.fst).Nodup ∧ ∀ l ∈ ord.lines, 0 < l.2

private theorem reservedBy_congr (f g : Nat → Option Order) (k : Sku) :
    ∀ n, (∀ i, i < n → f i = g i) → reservedBy f k n = reservedBy g k n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [reservedBy]
    rw [reservedBy_congr f g k n (fun i hi => h i (by omega)), h n (by omega)]

private theorem reservedBy_set (f : Nat → Option Order) (k : Sku) (o : Nat) (x : Option Order) :
    ∀ n, o < n → reservedBy (fun i => if i = o then x else f i) k n + placedDemand (f o) k =
      reservedBy f k n + placedDemand x k
  | 0, h => by omega
  | n + 1, h => by
    simp only [reservedBy]
    by_cases hn : o < n
    · have := reservedBy_set f k o x n hn
      have hne : n ≠ o := by omega
      simp only [hne, ite_false]; omega
    · have ho : o = n := by omega
      subst ho
      rw [reservedBy_congr _ f k o (fun i hi => by simp [show i ≠ o by omega])]
      simp; omega

private theorem demand_zero (ls : List (Sku × Nat)) (k : Sku) (h : ∀ l ∈ ls, l.1 ≠ k) :
    demand ls k = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨k', q⟩ := l
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [demand, h.1, ih h.2]

private theorem addLine_fst_old (ls : List (Sku × Nat)) (s : Sku) (q : Nat)
    (h : s ∈ ls.map Prod.fst) : (addLine ls s q).map Prod.fst = ls.map Prod.fst := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    by_cases hk : k = s
    · simp [addLine, hk]
    · simp only [List.map_cons, List.mem_cons] at h
      have h' : s ∈ ls.map Prod.fst := h.resolve_left (Ne.symm hk)
      simp [addLine, hk, ih h']

private theorem addLine_pos (ls : List (Sku × Nat)) (s : Sku) (q : Nat) (hq : 0 < q)
    (h : ∀ l ∈ ls, 0 < l.2) : ∀ l ∈ addLine ls s q, 0 < l.2 := by
  induction ls with
  | nil => simp [addLine, hq]
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    simp only [List.mem_cons, forall_eq_or_imp] at h
    by_cases hk : k = s
    · simp only [addLine, hk, ite_true, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simp at h; omega, h.2⟩
    · simp only [addLine, hk, ite_false, List.mem_cons, forall_eq_or_imp]
      exact ⟨h.1, ih h.2⟩

private theorem addLine_nodup (ls : List (Sku × Nat)) (s : Sku) (q : Nat)
    (h : (ls.map Prod.fst).Nodup) : ((addLine ls s q).map Prod.fst).Nodup := by
  by_cases hs : s ∈ ls.map Prod.fst
  · rwa [addLine_fst_old _ _ _ hs]
  · rw [addLine_new _ _ _ hs, List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hs ha

private theorem inv_init : Inv State.init where
  one_le := by decide
  zero := rfl
  fresh := fun _ _ => rfl
  present := fun i h1 h2 => by simp [State.init] at h2; omega
  resv := fun k => by
    show 0 = reservedBy (fun _ => none) k 1
    rfl
  le := fun _ => Nat.le_refl 0
  unknown := fun _ _ => rfl
  lines := fun _ _ h => by simp [State.init] at h

private theorem Inv.lt {st : State} (hi : Inv st) {o : Nat} {ord : Order}
    (h : st.orders o = some ord) : o < st.next := by
  false_or_by_contra
  rw [hi.fresh o (by omega)] at h; cases h

/-- Setting an order that is there to another keeps the invariant, when what is reserved changes
as the order does. -/
private theorem inv_set (st : State) (hi : Inv st) (o : Nat) (ord : Order) (h : st.orders o = some ord)
    (st' : State) (x : Order)
    (hx : (x.lines.map Prod.fst).Nodup ∧ ∀ l ∈ x.lines, 0 < l.2)
    (horders : st'.orders = fun i => if i = o then some x else st.orders i)
    (hnext : st'.next = st.next) (hknown : ∀ k, st'.known k = false → st.known k = false)
    (hres : ∀ k, st'.reserved k + placedDemand (some ord) k =
      st.reserved k + placedDemand (some x) k)
    (hle : ∀ k, st'.reserved k ≤ st'.stock k) (hstock : ∀ k, st'.stock k ≤ st.stock k) :
    Inv st' where
  one_le := hnext ▸ hi.one_le
  zero := by
    have : o ≠ 0 := by intro e; subst e; rw [hi.zero] at h; cases h
    rw [horders]; simp [Ne.symm this, hi.zero]
  fresh := fun i hle => by
    have := hi.lt h
    rw [horders]; simp [show i ≠ o by omega, hi.fresh i (by omega)]
  present := fun i h1 h2 => by
    rw [horders]; by_cases hio : i = o
    · simp [hio]
    · simp only [hio, ite_false]; exact hi.present i h1 (hnext ▸ h2)
  resv := fun k => by
    have e := reservedBy_set st.orders k o (some x) st.next (hi.lt h)
    rw [h] at e
    rw [hnext, horders]
    have := hres k; have := hi.resv k; omega
  le := hle
  unknown := fun k hk => by
    have := hi.unknown k (hknown k hk); have := hstock k; omega
  lines := fun i ord' h' => by
    rw [horders] at h'
    by_cases hio : i = o
    · simp [hio] at h'; subst h'; exact hx
    · simp [hio] at h'; exact hi.lines i ord' h'

private theorem placed_le (st : State) (hi : Inv st) (o : Nat) (ls : List (Sku × Nat))
    (h : st.orders o = some ⟨ls, .placed⟩) (k : Sku) : demand ls k ≤ st.reserved k := by
  have e := reservedBy_set st.orders k o none st.next (hi.lt h)
  rw [h] at e
  have := hi.resv k
  simp only [placedDemand] at e; omega

private theorem inv_step (st : State) (hi : Inv st) (c : Cmd) : Inv (step st c).1 := by
  cases c with
  | product s =>
    refine ⟨hi.one_le, hi.zero, hi.fresh, hi.present, hi.resv, hi.le, fun k hk => ?_, hi.lines⟩
    simp only [step, Bool.or_eq_false_iff] at hk
    exact hi.unknown k hk.2
  | receive s q =>
    simp only [step]
    split; · exact hi
    split; · exact hi
    next hs =>
    refine ⟨hi.one_le, hi.zero, hi.fresh, hi.present, hi.resv, fun k => ?_, fun k hk => ?_, hi.lines⟩
    · have := hi.le k; simp only; split <;> omega
    · simp only at hk ⊢
      have : k ≠ s := by intro e; subst e; simp_all
      simp [this, hi.unknown k hk]
  | order =>
    refine ⟨by simp [step], ?_, fun i hle => ?_, fun i h1 h2 => ?_, fun k => ?_, hi.le, hi.unknown,
      fun i ord h => ?_⟩
    · have := hi.one_le; simp [step, show (0 : Nat) ≠ st.next by omega, hi.zero]
    · simp only [step] at hle ⊢; simp [show i ≠ st.next by omega, hi.fresh i (by omega)]
    · simp only [step] at h2 ⊢
      by_cases hin : i = st.next
      · simp [hin]
      · simp only [hin, ite_false]; exact hi.present i h1 (by omega)
    · simp only [step, reservedBy, placedDemand]
      rw [hi.resv k]
      exact reservedBy_congr _ _ k _ (fun i hi => by simp [show i ≠ st.next by omega])
    · simp only [step] at h
      by_cases hin : i = st.next
      · simp [hin] at h; subst h; simp
      · simp [hin] at h; exact hi.lines i ord h
  | add o s q =>
    simp only [step]
    split; · exact hi
    next hq =>
    rcases h : st.orders o with _ | ord
    · exact hi
    simp only
    split; · exact hi
    split; · exact hi
    next hd =>
    obtain ⟨ls, stt⟩ := ord
    simp only [ne_eq, Decidable.not_not] at hd; subst hd
    have hl := hi.lines o _ h
    refine inv_set st hi o _ h _ ⟨addLine ls s q, .draft⟩
      ⟨addLine_nodup _ _ _ hl.1, addLine_pos _ _ _ (by omega) hl.2⟩ rfl rfl (fun _ h => h)
      (fun k => by simp [placedDemand, setOrder]) hi.le (fun _ => Nat.le_refl _)
  | place o =>
    simp only [step]
    rcases h : st.orders o with _ | ord
    · exact hi
    simp only
    split; · exact hi
    split; · exact hi
    next hd hne =>
    rcases hs : short st ord.lines with _ | k
    · simp only
      obtain ⟨ls, stt⟩ := ord
      simp only [ne_eq, Decidable.not_not] at hd; subst hd
      have hall : ∀ l ∈ ls, ¬ st.stock l.1 < st.reserved l.1 + demand ls l.1 := by
        intro l hl
        have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hs) l hl
        simpa using this
      refine inv_set st hi o _ h _ ⟨ls, .placed⟩ (hi.lines o ⟨ls, .draft⟩ h) rfl rfl (fun _ h => h)
        (fun k => by simp [placedDemand]) (fun k => ?_) (fun _ => Nat.le_refl _)
      simp only [setOrder]
      by_cases hk : ∃ l ∈ ls, l.1 = k
      · obtain ⟨l, hl, e⟩ := hk; subst e; have := hall l hl; omega
      · rw [demand_zero ls k (fun l hl e => hk ⟨l, hl, e⟩)]; exact hi.le k
    · exact hi
  | ship o =>
    simp only [step]
    rcases h : st.orders o with _ | ord
    · exact hi
    simp only
    split; · exact hi
    next hp =>
    obtain ⟨ls, stt⟩ := ord
    simp only [ne_eq, Decidable.not_not] at hp; subst hp
    have hd := placed_le st hi o ls h
    refine inv_set st hi o _ h _ ⟨ls, .shipped⟩ (hi.lines o ⟨ls, .placed⟩ h) rfl rfl (fun _ h => h)
      (fun k => ?_) (fun k => ?_) (fun k => Nat.sub_le _ _)
    · have := hd k; simp only [placedDemand]; omega
    · have := hi.le k; simp only; omega
  | cancel o =>
    simp only [step]
    rcases h : st.orders o with _ | ord
    · exact hi
    obtain ⟨ls, stt⟩ := ord
    cases stt with
    | draft =>
      exact inv_set st hi o _ h _ ⟨ls, .cancelled⟩ (hi.lines o ⟨ls, .draft⟩ h) rfl rfl (fun _ h => h)
        (fun k => by simp [placedDemand, setOrder]) hi.le (fun _ => Nat.le_refl _)
    | placed =>
      have hd := placed_le st hi o ls h
      refine inv_set st hi o _ h _ ⟨ls, .cancelled⟩ (hi.lines o ⟨ls, .placed⟩ h) rfl rfl (fun _ h => h)
        (fun k => ?_) (fun k => ?_) (fun _ => Nat.le_refl _)
      · have := hd k; simp only [placedDemand]; omega
      · have := hi.le k; simp only [setOrder]; omega
    | shipped => exact hi
    | cancelled => exact hi

private theorem inv_run (cmds : List Cmd) : ∀ st, Inv st → Inv (run st cmds) := by
  induction cmds with
  | nil => intro st h; exact h
  | cons c cs ih => intro st h; exact ih _ (inv_step st h c)

private theorem inv_reachable (st : State) (h : Reachable st) : Inv st := by
  obtain ⟨cmds, rfl⟩ := h
  exact inv_run cmds _ inv_init

private theorem run_append (st : State) (cs ds : List Cmd) :
    run st (cs ++ ds) = run (run st cs) ds := by
  simp [run, List.foldl_append]

theorem reachable_init : Reachable State.init := ⟨[], rfl⟩

theorem reachable_step (st : State) (c : Cmd) (h : Reachable st) : Reachable (step st c).1 := by
  obtain ⟨cmds, rfl⟩ := h
  exact ⟨cmds ++ [c], by rw [run_append]; rfl⟩

private theorem next_run (cmds : List Cmd) : ∀ st, (run st cmds).next = st.next + cmds.count .order := by
  induction cmds with
  | nil => intro st; rfl
  | cons c cs ih =>
    intro st
    rw [run_cons, ih, List.count_cons]
    by_cases hc : c = .order
    · subst hc; simp [step]; omega
    · rw [next_only_by_order st c hc]; simp [hc]

/-- The orders are numbered 1, 2, 3...: the `n`th `order` command answers `order n`. -/
theorem order_numbered (cmds : List Cmd) :
    (step (run State.init cmds) .order).2 = .ok s!"order {cmds.count .order + 1}" := by
  rw [(order_new _).1, next_run]
  simp [State.init, Nat.add_comm]

/-- After some commands, the orders there are are those numbered 1 to the number of `order`
commands. -/
theorem orders_there (cmds : List Cmd) (i : Nat) :
    (run State.init cmds).orders i ≠ none ↔ 1 ≤ i ∧ i ≤ cmds.count .order := by
  have hi := inv_run cmds _ inv_init
  have hn : (run State.init cmds).next = 1 + cmds.count .order := next_run cmds State.init
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · false_or_by_contra; have : i = 0 := by omega
      subst this; exact h hi.zero
    · false_or_by_contra; exact h (hi.fresh i (by omega))
  · intro ⟨h1, h2⟩; exact hi.present i h1 (by omega)

private theorem reservedBy_past (f : Nat → Option Order) (k : Sku) (m : Nat)
    (h : ∀ i, m ≤ i → f i = none) : ∀ n, m ≤ n → reservedBy f k n = reservedBy f k m
  | 0, hn => by rw [show m = 0 by omega]
  | n + 1, hn => by
    by_cases e : m = n + 1
    · rw [e]
    · simp only [reservedBy]; rw [h n (by omega), reservedBy_past f k m h n (by omega)]; rfl

/-- What is reserved of a SKU is what the placed orders ask for: all of them, as there are none
from `n` on. -/
theorem reserved_by_placed (st : State) (h : Reachable st) (k : Sku) (n : Nat)
    (hn : ∀ i, n ≤ i → st.orders i = none) : st.reserved k = reservedBy st.orders k n := by
  have hi := inv_reachable st h
  rw [hi.resv k]
  by_cases hle : st.next ≤ n
  · exact (reservedBy_past _ k _ hi.fresh n hle).symm
  · exact reservedBy_past _ k _ hn st.next (by omega)

/-- What is free is never less than nothing: no more is reserved than there is. -/
theorem reserved_le_stock (st : State) (h : Reachable st) (k : Sku) :
    st.reserved k ≤ st.stock k := (inv_reachable st h).le k

/-- A new product has nothing in stock, and nothing of it is reserved. -/
theorem unknown_has_nothing (st : State) (h : Reachable st) (k : Sku) (hk : st.known k = false) :
    st.stock k = 0 ∧ st.reserved k = 0 := by
  have hi := inv_reachable st h
  have := hi.unknown k hk; have := hi.le k; omega

/-- An order has at most one line of each SKU, and none of 0. -/
theorem lines_one_per_sku (st : State) (h : Reachable st) (i : Nat) (ord : Order)
    (ho : st.orders i = some ord) :
    (ord.lines.map Prod.fst).Nodup ∧ ∀ l ∈ ord.lines, 0 < l.2 :=
  (inv_reachable st h).lines i ord ho

/-- Shipping takes what the order has out of the stock and of what is reserved, all of it. -/
theorem ship_takes_all (st : State) (hr : Reachable st) (o : Nat) (ord : Order)
    (h : st.orders o = some ord) (hp : ord.status = .placed) (k : Sku) :
    (step st (.ship o)).1.stock k + demand ord.lines k = st.stock k ∧
    (step st (.ship o)).1.reserved k + demand ord.lines k = st.reserved k := by
  have hi := inv_reachable st hr
  obtain ⟨ls, stt⟩ := ord
  simp only at hp; subst hp
  have := placed_le st hi o ls h k
  have := hi.le k
  obtain ⟨_, _, _, h1, h2, _⟩ := ship_ok st o _ h rfl
  rw [h1, h2]; simp only; omega

/-- Cancelling a placed order gives back all it reserved. -/
theorem cancel_gives_back (st : State) (hr : Reachable st) (o : Nat) (ord : Order)
    (h : st.orders o = some ord) (hp : ord.status = .placed) (k : Sku) :
    (step st (.cancel o)).1.reserved k + demand ord.lines k = st.reserved k := by
  have hi := inv_reachable st hr
  obtain ⟨ls, stt⟩ := ord
  simp only at hp; subst hp
  have := placed_le st hi o ls h k
  obtain ⟨_, _, _, _, h2, _⟩ := cancel_placed st o _ h rfl
  rw [h2]; simp only; omega

end Shop.Spec
