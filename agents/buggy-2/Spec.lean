import Shop.Impl
/-
The specification of the shop (SPEC.md), as theorems about `Shop.step`, `Shop.run` and
`Shop.State.init`.
-/
namespace Shop.Spec
open Shop

/-! ## Words of the specification -/

/-- What is free of a product: what there is of it and is not reserved. -/
def free (st : State) (s : Sku) : Nat := st.stock s - st.reserved s

/-- The orders of `st`, with order `o` being `ord`. -/
def withOrder (st : State) (o : Nat) (ord : Order) : Nat → Option Order :=
  fun i => if i = o then some ord else st.orders i

/-- `ls'` is `ls` with a line of `q` of `s` more: if `ls` has a line of `s`, that line has `q`
more; if not, a new line `(s, q)` comes last. -/
def AddedLine (ls : List (Sku × Nat)) (s : Sku) (q : Nat) (ls' : List (Sku × Nat)) : Prop :=
  (s ∉ ls.map Prod.fst ∧ ls' = ls ++ [(s, q)]) ∨
  (∃ pre q' post, ls = pre ++ (s, q') :: post ∧ s ∉ pre.map Prod.fst ∧
    ls' = pre ++ (s, q' + q) :: post)

/-- How many `order` commands there are. -/
def orderCount (cmds : List Cmd) : Nat := cmds.countP fun c => decide (c = .order)

/-- A state the shop can be in: the one some commands lead to from the shop with nothing. -/
def Reachable (st : State) : Prop := ∃ cmds, run State.init cmds = st

/-! ## Lemmas -/

theorem addLine_added (ls : List (Sku × Nat)) (s : Sku) (q : Nat) :
    AddedLine ls s q (addLine ls s q) := by
  induction ls with
  | nil => left; simp [addLine]
  | cons l ls ih =>
    obtain ⟨k, q'⟩ := l
    by_cases h : k = s
    · subst h
      right
      exact ⟨[], q', ls, rfl, by simp, by simp [addLine]⟩
    · rcases ih with ⟨hn, he⟩ | ⟨pre, q'', post, h1, h2, h3⟩
      · left
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨fun e => h e.symm, hn⟩
        · simp [addLine, h, he]
      · right
        refine ⟨(k, q') :: pre, q'', post, by simp [h1], ?_, by simp [addLine, h, h3]⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun e => h e.symm, h2⟩

theorem le_demand (ls : List (Sku × Nat)) (l : Sku × Nat) (h : l ∈ ls) : l.2 ≤ demand ls l.1 := by
  induction ls with
  | nil => simp at h
  | cons x ls ih =>
    obtain ⟨k, q⟩ := x
    simp only [demand]
    rcases List.mem_cons.mp h with e | e
    · subst e; simp
    · have := ih e; omega

theorem step_next (st : State) (c : Cmd) :
    (step st c).1.next = st.next + if c = .order then 1 else 0 := by
  cases c <;> simp only [step] <;> (repeat' split) <;> simp_all [setOrder]

theorem run_next (st : State) (cmds : List Cmd) :
    (run st cmds).next = st.next + orderCount cmds := by
  induction cmds generalizing st with
  | nil => simp [run, orderCount]
  | cons c cs ih =>
    have h1 : run st (c :: cs) = run (step st c).1 cs := rfl
    rw [h1, ih, step_next]
    simp only [orderCount, List.countP_cons]
    by_cases hc : c = .order <;> simp [hc] <;> omega

/-- No order is numbered from `next` on. -/
def Fresh (st : State) : Prop := ∀ i, st.next ≤ i → st.orders i = none

theorem step_fresh (st : State) (c : Cmd) (h : Fresh st) : Fresh (step st c).1 := by
  intro i hi
  rw [step_next] at hi
  cases c with
  | order =>
    simp only [step] at hi ⊢
    have : i ≠ st.next := by simp at hi; omega
    simp [this, h i (by simp at hi; omega)]
  | _ =>
    have hn := h i (by simp at hi; omega)
    simp only [step]
    (repeat' split) <;> simp_all [setOrder] <;> (rintro rfl; simp_all)

theorem run_fresh (st : State) (cmds : List Cmd) (h : Fresh st) : Fresh (run st cmds) := by
  induction cmds generalizing st with
  | nil => exact h
  | cons c cs ih => exact ih _ (step_fresh st c h)

/-! ## The specification -/

/-- The shop with nothing: no products, nothing of any, nothing reserved, no orders. -/
theorem init_spec :
    (∀ s, State.init.known s = false ∧ State.init.stock s = 0 ∧ State.init.reserved s = 0) ∧
    ∀ i, State.init.orders i = none := by
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩

/-- `run` does the commands one after the other. -/
theorem run_nil (st : State) : run st [] = st := rfl

theorem run_cons (st : State) (c : Cmd) (cs : List Cmd) :
    run st (c :: cs) = run (step st c).1 cs := rfl

/-- When the reply is an error, the command changes nothing. -/
theorem error_changes_nothing (st : State) (c : Cmd) (why : String)
    (h : (step st c).2 = .error why) : (step st c).1 = st := by
  cases c <;> simp only [step] at h ⊢ <;> (repeat' split) <;> simp_all

/-- A command that succeeds answers `""`, but for `order`. -/
theorem ok_is_empty (st : State) (c : Cmd) (out : String)
    (h : (step st c).2 = .ok out) (hc : c ≠ .order) : out = "" := by
  cases c <;> simp only [step] at h <;> (repeat' split at h) <;> simp_all

/-! ### Products -/

theorem product_spec (st : State) (s : Sku) :
    step st (.product s) = ({ st with known := fun k => decide (k = s) || st.known k }, .ok "") := by
  simp only [step, Prod.mk.injEq, and_true]
  have : (fun k => (k == s || st.known k)) = fun k => decide (k = s) || st.known k := by
    funext k
    by_cases e : k = s <;> simp [e]
  rw [this]

/-- The product there is again changes nothing. -/
theorem product_again (st : State) (s : Sku) (h : st.known s = true) :
    step st (.product s) = (st, .ok "") := by
  simp only [step, Prod.mk.injEq, and_true]
  have : (fun k => (k == s || st.known k)) = st.known := by
    funext k
    by_cases e : k = s
    · subst e; simp [h]
    · simp [e]
  rw [this]

theorem receive_zero (st : State) (s : Sku) :
    step st (.receive s 0) = (st, .error "bad command") := by
  simp [step]

theorem receive_no_product (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0)
    (hs : st.known s = false) :
    step st (.receive s q) = (st, .error s!"no product {s}") := by
  simp [step, hq, hs]

theorem receive_ok (st : State) (s : Sku) (q : Nat) (hq : q ≠ 0) (hs : st.known s = true) :
    step st (.receive s q) =
      ({ st with stock := fun k => if k = s then st.stock k + q else st.stock k }, .ok "") := by
  simp [step, hq, hs]

/-! ### Orders -/

/-- After commands with `n - 1` orders, `order` makes order `n`, a new one, a draft with no
lines, and answers `order n`; nothing else changes but the shop's own counter. -/
theorem order_spec (cmds : List Cmd) :
    let st := run State.init cmds
    let n := orderCount cmds + 1
    st.orders n = none ∧
    ∃ nxt, step st .order =
      ({ st with orders := fun i => if i = n then some ⟨[], .draft⟩ else st.orders i,
                 next := nxt }, .ok s!"order {n}") := by
  intro st n
  have hn : st.next = n := by
    show (run State.init cmds).next = orderCount cmds + 1
    rw [run_next]; simp [State.init]; omega
  refine ⟨?_, st.next + 1, ?_⟩
  · exact run_fresh State.init cmds (fun _ _ => rfl) n (Nat.le_of_eq hn)
  · simp [step, hn]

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

theorem add_ok (st : State) (o : Nat) (s : Sku) (q : Nat) (ord : Order) (hq : q ≠ 0)
    (ho : st.orders o = some ord) (hs : st.known s = true) (hd : ord.status = .draft) :
    ∃ ls', AddedLine ord.lines s q ls' ∧
      step st (.add o s q) = ({ st with orders := withOrder st o ⟨ls', .draft⟩ }, .ok "") := by
  refine ⟨addLine ord.lines s q, addLine_added _ _ _, ?_⟩
  obtain ⟨ls, status⟩ := ord
  simp only at hd
  subst hd
  simp [step, hq, ho, hs, setOrder] <;> rfl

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

/-- If a line of a draft asks for more than is free, placing it is a `not enough` error for
a SKU of its lines. -/
theorem place_short (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) (l : Sku × Nat) (hl : l ∈ ord.lines) (hf : free st l.1 < l.2) :
    ∃ k ∈ ord.lines.map Prod.fst, step st (.place o) = (st, .error s!"not enough {k}") := by
  have hne : ord.lines ≠ [] := by intro e; simp [e] at hl
  have hl' : ∃ x ∈ ord.lines, st.stock x.1 ≤ st.reserved x.1 + demand ord.lines x.1 := by
    refine ⟨l, hl, ?_⟩
    have := le_demand _ _ hl
    simp only [free] at hf
    omega
  cases hsh : short st ord.lines with
  | none =>
    simp only [short, Option.map_eq_none_iff, List.find?_eq_none] at hsh
    obtain ⟨x, hx, hx'⟩ := hl'
    exact absurd (by simpa using hx') (hsh x hx)
  | some k =>
    refine ⟨k, ?_, by simp [step, ho, hd, hne, hsh]⟩
    simp only [short, Option.map_eq_some_iff] at hsh
    obtain ⟨x, hx, rfl⟩ := hsh
    exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, rfl⟩

/-- When placing succeeds, the order was a draft with lines, each of which there was enough
free of; it becomes placed and what it has is reserved. -/
theorem place_ok (st : State) (o : Nat) (ord : Order) (out : String)
    (ho : st.orders o = some ord) (h : (step st (.place o)).2 = .ok out) :
    ord.status = .draft ∧ ord.lines ≠ [] ∧ (∀ l ∈ ord.lines, l.2 ≤ free st l.1) ∧
    step st (.place o) =
      ({ st with orders := withOrder st o ⟨ord.lines, .placed⟩,
                 reserved := fun k => st.reserved k + demand ord.lines k }, .ok "") := by
  by_cases hd : ord.status = .draft
  · by_cases hne : ord.lines = []
    · simp [step, ho, hd, hne] at h
    · by_cases hf : ∀ l ∈ ord.lines, l.2 ≤ free st l.1
      · refine ⟨hd, hne, hf, ?_⟩
        cases hsh : short st ord.lines with
        | some k => simp [step, ho, hd, hne, hsh] at h
        | none =>
          obtain ⟨ls, status⟩ := ord
          simp only at hd
          subst hd
          simp [step, ho, hne, hsh, setOrder] <;> rfl
      · simp only [Classical.not_forall, Nat.not_le] at hf
        obtain ⟨l, hl, hl'⟩ := hf
        obtain ⟨k, -, hk⟩ := place_short st o ord ho hd l hl hl'
        rw [hk] at h
        simp at h
  · simp [step, ho, hd] at h

/-- What SPEC.md says `place` does once a draft has lines: it fails with `not enough K` for
the first line, in the order they were added, of which there are not that many free; if there
is no such line, the order is placed and what it has is reserved. -/
def PlaceSpec : Prop :=
  ∀ st o ord, Reachable st → st.orders o = some ord → ord.status = .draft → ord.lines ≠ [] →
    (∀ pre k q post, ord.lines = pre ++ (k, q) :: post → (∀ l ∈ pre, l.2 ≤ free st l.1) →
      free st k < q → step st (.place o) = (st, .error s!"not enough {k}")) ∧
    ((∀ l ∈ ord.lines, l.2 ≤ free st l.1) →
      step st (.place o) =
        ({ st with orders := withOrder st o ⟨ord.lines, .placed⟩,
                   reserved := fun k => st.reserved k + demand ord.lines k }, .ok ""))

/-- The implementation does not do what SPEC.md says of `place`: with 1 APPLE free, placing an
order of 1 APPLE answers `not enough APPLE`. -/
theorem place_spec_fails : ¬ PlaceSpec := by
  intro h
  let cmds := [Cmd.product "APPLE", .receive "APPLE" 1, .order, .add 1 "APPLE" 1]
  have ho : (run State.init cmds).orders 1 = some ⟨[("APPLE", 1)], .draft⟩ := by decide
  have h2 := (h (run State.init cmds) 1 _ ⟨cmds, rfl⟩ ho rfl (by simp)).2 (by
    intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    decide)
  have h3 := congrArg Prod.snd h2
  have h4 : (step (run State.init cmds) (.place 1)).2 = .error "not enough APPLE" := by decide
  rw [h4] at h3
  simp at h3

/-- Nor does it with the first line short: with 1 APPLE free and no PEAR, placing 1 APPLE and
1 PEAR answers `not enough APPLE`, not `not enough PEAR`. -/
theorem place_first_short_fails :
    ¬ ∀ st o ord, Reachable st → st.orders o = some ord → ord.status = .draft →
      ∀ pre k q post, ord.lines = pre ++ (k, q) :: post → (∀ l ∈ pre, l.2 ≤ free st l.1) →
        free st k < q → step st (.place o) = (st, .error s!"not enough {k}") := by
  intro h
  let cmds := [Cmd.product "APPLE", .product "PEAR", .receive "APPLE" 1, .order,
    .add 1 "APPLE" 1, .add 1 "PEAR" 1]
  have ho : (run State.init cmds).orders 1 =
      some ⟨[("APPLE", 1), ("PEAR", 1)], .draft⟩ := by decide
  have h2 := h (run State.init cmds) 1 _ ⟨cmds, rfl⟩ ho rfl [("APPLE", 1)] "PEAR" 1 [] rfl
    (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; decide) (by decide)
  have h3 := congrArg Prod.snd h2
  have h4 : (step (run State.init cmds) (.place 1)).2 = .error "not enough APPLE" := by decide
  rw [h4] at h3
  exact absurd h3 (by decide)

theorem ship_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.ship o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem ship_not_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status ≠ .placed) :
    step st (.ship o) = (st, .error s!"order {o} is {ord.status.name}") := by
  simp [step, ho, hp]

theorem ship_ok (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    step st (.ship o) =
      ({ st with orders := withOrder st o ⟨ord.lines, .shipped⟩,
                 stock := fun k => st.stock k - demand ord.lines k,
                 reserved := fun k => st.reserved k - demand ord.lines k }, .ok "") := by
  obtain ⟨ls, status⟩ := ord
  simp only at hp
  subst hp
  simp [step, ho, setOrder] <;> rfl

theorem cancel_no_order (st : State) (o : Nat) (ho : st.orders o = none) :
    step st (.cancel o) = (st, .error s!"no order {o}") := by
  simp [step, ho]

theorem cancel_draft (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hd : ord.status = .draft) :
    step st (.cancel o) = ({ st with orders := withOrder st o ⟨ord.lines, .cancelled⟩ }, .ok "") := by
  obtain ⟨ls, status⟩ := ord
  simp only at hd
  subst hd
  simp [step, ho, setOrder] <;> rfl

theorem cancel_placed (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hp : ord.status = .placed) :
    step st (.cancel o) =
      ({ st with orders := withOrder st o ⟨ord.lines, .cancelled⟩,
                 reserved := fun k => st.reserved k - demand ord.lines k }, .ok "") := by
  obtain ⟨ls, status⟩ := ord
  simp only at hp
  subst hp
  simp [step, ho, setOrder] <;> rfl

theorem cancel_other (st : State) (o : Nat) (ord : Order) (ho : st.orders o = some ord)
    (hs : ord.status = .shipped ∨ ord.status = .cancelled) :
    step st (.cancel o) = (st, .error s!"order {o} is {ord.status.name}") := by
  rcases hs with hs | hs <;> simp [step, ho, hs, Status.name]

end Shop.Spec
