import Shop.Spec
namespace Shop

/-! ## Sums -/

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Changing one term of a sum. -/
theorem sumTo_change {n i : Nat} {f g : Nat → Nat} (hi : i < n)
    (h : ∀ j, j ≠ i → f j = g j) : sumTo n f + g i = sumTo n g + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hn : i = n
    · subst hn
      rw [sumTo_congr (fun j hj => h j (by omega))]
      omega
    · have := ih (by omega)
      rw [h n (Ne.symm hn)]
      omega

theorem le_sumTo {n i : Nat} {f : Nat → Nat} (hi : i < n) : f i ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hn : i = n
    · subst hn; omega
    · have := ih (by omega); omega

/-! ## Demand -/

theorem demand_eq_zero {ls : List (Sku × Nat)} {k : Sku} (h : ∀ l ∈ ls, l.1 ≠ k) :
    demand ls k = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨a, q⟩ := l
    simp only [demand]
    have ha : a ≠ k := h (a, q) (by simp)
    simp [ha, ih (fun l hl => h l (by simp [hl]))]

/-! ## Reachable states -/

theorem reachable_init : Reachable State.init := ⟨[], rfl⟩

theorem reachable_step {st : State} (h : Reachable st) (c : Cmd) : Reachable (step st c).1 := by
  obtain ⟨cmds, rfl⟩ := h
  exact ⟨cmds ++ [c], by simp [run, List.foldl_append]⟩

theorem reachable_ind {P : State → Prop} (h0 : P State.init)
    (hs : ∀ st c, Reachable st → P st → P (step st c).1) : ∀ st, Reachable st → P st := by
  intro st ⟨cmds, hst⟩
  subst hst
  suffices ∀ st, Reachable st → P st → P (run st cmds) from this _ reachable_init h0
  induction cmds with
  | nil => intro st _ h; exact h
  | cons c cs ih =>
    intro st hr h
    exact ih _ (reachable_step hr c) (hs st c hr h)

/-! ## The invariant -/

structure Inv (st : State) : Prop where
  fresh    : ∀ i, st.next ≤ i → st.orders i = none
  le       : ∀ k, st.reserved k ≤ st.stock k
  placed   : ∀ k, st.reserved k = placedDemand st k

def term (oo : Option Order) (k : Sku) : Nat :=
  match oo with
  | some ord => if ord.status = .placed then demand ord.lines k else 0
  | none => 0

theorem placedDemand_eq (st : State) (k : Sku) :
    placedDemand st k = sumTo st.next (fun i => term (st.orders i) k) := rfl

theorem lt_next {st : State} (hf : ∀ i, st.next ≤ i → st.orders i = none) {o : Nat} {ord : Order}
    (ho : st.orders o = some ord) : o < st.next := by
  false_or_by_contra
  have := hf o (by omega)
  simp_all

/-- Replacing one order changes the placed demand by the difference of its terms. -/
theorem placedDemand_set {st : State} (hf : ∀ i, st.next ≤ i → st.orders i = none)
    {o : Nat} {ord : Order} (ho : st.orders o = some ord) (ord' : Order) (k : Sku) :
    placedDemand (setOrder st o ord') k + term (some ord) k
      = placedDemand st k + term (some ord') k := by
  simp only [placedDemand_eq, setOrder]
  have h := sumTo_change (n := st.next) (i := o)
    (f := fun i => term (if i = o then some ord' else st.orders i) k)
    (g := fun i => term (st.orders i) k) (lt_next hf ho)
    (fun j hj => by simp [hj])
  simp only [ite_true, ho] at h
  exact h

theorem inv_init : Inv State.init where
  fresh := fun _ _ => rfl
  le := fun _ => Nat.le_refl _
  placed := fun _ => by simp [placedDemand, State.init, sumTo]

theorem short_none {st : State} {ls : List (Sku × Nat)} (h : short st ls = none) (k : Sku)
    (hk : st.reserved k ≤ st.stock k) : st.reserved k + demand ls k ≤ st.stock k := by
  simp only [short, Option.map_eq_none_iff, List.find?_eq_none] at h
  by_cases hm : ∃ l ∈ ls, l.1 = k
  · obtain ⟨l, hl, rfl⟩ := hm
    have := h l hl
    simp at this
    omega
  · simp only [not_exists, not_and] at hm
    rw [demand_eq_zero hm]
    omega

theorem term_le {st : State} (h : Inv st) {o : Nat} {ord : Order} (ho : st.orders o = some ord)
    (k : Sku) : term (some ord) k ≤ st.reserved k := by
  rw [h.placed k, placedDemand_eq]
  have := le_sumTo (f := fun i => term (st.orders i) k) (lt_next h.fresh ho)
  simp only [ho] at this
  exact this

theorem fresh_set {st : State} (h : Inv st) {o : Nat} {ord : Order} (ho : st.orders o = some ord)
    (ord' : Order) : ∀ i, st.next ≤ i → (setOrder st o ord').orders i = none := by
  intro i hi
  simp only [setOrder]
  have : i ≠ o := fun e => by subst e; have := lt_next h.fresh ho; omega
  simp [this, h.fresh i hi]

theorem inv_step {st : State} (h : Inv st) (c : Cmd) : Inv (step st c).1 := by
  cases c with
  | product s =>
    exact ⟨h.fresh, h.le, h.placed⟩
  | receive s q =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    refine ⟨h.fresh, fun k => ?_, h.placed⟩
    have := h.le k
    dsimp only
    split <;> omega
  | order =>
    refine ⟨fun i hi => ?_, h.le, fun k => ?_⟩
    · simp only [step] at hi ⊢
      have : i ≠ st.next := by omega
      simp [this, h.fresh i (by omega)]
    · dsimp only [step]
      rw [h.placed k]
      simp only [placedDemand_eq, sumTo]
      have := sumTo_congr (n := st.next)
        (f := fun i => term (if i = st.next then some ⟨[], .draft⟩ else st.orders i) k)
        (g := fun i => term (st.orders i) k) (fun i hi => by simp [Nat.ne_of_lt hi])
      simp only [term, ite_true, reduceCtorEq, ite_false, Nat.add_zero]
      exact this.symm
  | add o s q =>
    simp only [step]
    split; · exact h
    split
    · exact h
    · rename_i ord ho
      split; · exact h
      split; · exact h
      rename_i _ hd
      refine ⟨fun i hi => ?_, h.le, fun k => ?_⟩
      · simp only [setOrder] at hi ⊢
        have : i ≠ o := fun e => by subst e; have := lt_next h.fresh ho; omega
        simp [this, h.fresh i hi]
      · have := placedDemand_set h.fresh ho { ord with lines := addLine ord.lines s q } k
        simp only [term, Decidable.not_not] at this hd
        simp [hd] at this
        show st.reserved k = _
        rw [h.placed k, hd]
        exact this.symm
  | place o =>
    simp only [step]
    split; · exact h
    rename_i ord ho
    split; · exact h
    rename_i hd
    split; · exact h
    split; · exact h
    rename_i hs
    simp only [ne_eq, Decidable.not_not] at hd
    have hp := placedDemand_set h.fresh ho { ord with status := .placed }
    refine ⟨fresh_set h ho _, fun k => short_none hs k (h.le k), fun k => ?_⟩
    have := hp k
    simp only [term, hd, reduceCtorEq, ite_false, ite_true, Nat.add_zero] at this
    show st.reserved k + demand ord.lines k = placedDemand (setOrder st o _) k
    rw [h.placed k, this]
  | ship o =>
    simp only [step]
    split; · exact h
    rename_i ord ho
    split; · exact h
    rename_i hd
    simp only [ne_eq, Decidable.not_not] at hd
    have hp := placedDemand_set h.fresh ho { ord with status := .shipped }
    refine ⟨fresh_set h ho _, fun k => ?_, fun k => ?_⟩
    · have := h.le k
      show st.reserved k - _ ≤ st.stock k - _
      omega
    · have := hp k
      have hle := term_le h ho k
      simp only [term, hd, reduceCtorEq, ite_false, ite_true, Nat.add_zero] at this hle
      show st.reserved k - demand ord.lines k = placedDemand (setOrder st o _) k
      have := h.placed k
      omega
  | cancel o =>
    simp only [step]
    split; · exact h
    rename_i ord ho
    split
    · rename_i hd
      have hp := placedDemand_set h.fresh ho { ord with status := .cancelled }
      refine ⟨fresh_set h ho _, h.le, fun k => ?_⟩
      have := hp k
      simp only [term, hd, reduceCtorEq, ite_false, Nat.add_zero] at this
      show st.reserved k = _
      rw [h.placed k, this]
    · rename_i hd
      have hp := placedDemand_set h.fresh ho { ord with status := .cancelled }
      refine ⟨fresh_set h ho _, fun k => ?_, fun k => ?_⟩
      · have := h.le k
        show st.reserved k - _ ≤ st.stock k
        omega
      · have := hp k
        have hle := term_le h ho k
        simp only [term, hd, reduceCtorEq, ite_false, ite_true, Nat.add_zero] at this hle
        show st.reserved k - demand ord.lines k = placedDemand (setOrder st o _) k
        have := h.placed k
        omega
    · exact h

theorem inv_of_reachable : ∀ st, Reachable st → Inv st :=
  reachable_ind inv_init (fun _ c _ h => inv_step h c)

/-! ## The five properties -/

theorem freeNeverNegative : FreeNeverNegative :=
  fun st hr k => (inv_of_reachable st hr).le k

theorem reservedIsPlaced : ReservedIsPlaced :=
  fun st hr k => (inv_of_reachable st hr).placed k

theorem stockMovesOnlyByReceiveAndShip : StockMovesOnlyByReceiveAndShip := by
  intro st hr c k
  have h := inv_of_reachable st hr
  cases c with
  | receive s q =>
    simp only [step]
    split
    · simp [Reply.accepted]
    split
    · simp [Reply.accepted]
    · dsimp only
      by_cases hk : k = s <;> simp [hk, Reply.accepted]
  | ship o =>
    simp only [step]
    split
    · simp [Reply.accepted]
    rename_i ord ho
    split
    · simp [Reply.accepted]
    rename_i hd
    simp only [ne_eq, Decidable.not_not] at hd
    intro _
    have hle := term_le h ho k
    have := h.le k
    simp only [term, hd, ite_true] at hle
    simp only [demandOf, ho]
    show st.stock k - demand ord.lines k + demand ord.lines k = st.stock k
    omega
  | product s => rfl
  | order => rfl
  | add o s q =>
    simp only [step]
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    rfl
  | place o =>
    simp only [step]
    split; · rfl
    split; · rfl
    split; · rfl
    split <;> rfl
  | cancel o =>
    simp only [step]
    split; · rfl
    split <;> rfl

theorem errorsChangeNothing : ErrorsChangeNothing := by
  intro st c h
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split) <;> simp_all [Reply.accepted]

theorem finishedOrdersStay : FinishedOrdersStay := by
  intro st hr c o ord ho hs
  have h := inv_of_reachable st hr
  have hlt := lt_next h.fresh ho
  cases c <;> simp only [step, setOrder] <;> (repeat' split) <;> (try simp_all) <;>
    (try (intro e; subst e; simp_all)) <;> omega

end Shop
