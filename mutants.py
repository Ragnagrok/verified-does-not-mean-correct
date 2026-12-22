# The bugs: each is a patch to Shop/Impl.lean, a mistake that someone could make
# reading SPEC-1.md. `python3 mutate.py` runs the proofs and the checks on each.
MUTANTS = [
    ('place-refuses-exact', 'place refuses an order that takes exactly what is free',
     [('st.stock l.1 < st.reserved l.1 + demand lines l.1', 'st.stock l.1 ≤ st.reserved l.1 + demand lines l.1')]),
    ('place-no-check', 'place reserves without looking at what is free',
     [('(lines.find? fun l => st.stock l.1 < st.reserved l.1 + demand lines l.1)', '(lines.find? fun _ => false)')]),
    ('place-ignores-reserved', 'place counts what is reserved as free',
     [('st.stock l.1 < st.reserved l.1 + demand lines l.1', 'st.stock l.1 < demand lines l.1')]),
    ('place-reserves-twice', 'place reserves twice what the order asks for',
     [('st.reserved k + demand ord.lines k }', 'st.reserved k + 2 * demand ord.lines k }')]),
    ('place-empty', 'place accepts an empty order',
     [('else if ord.lines = [] then', 'else if False then')]),
    ('place-names-last', 'not enough names the last line that is short, not the first',
     [('(lines.find? fun l', '(lines.reverse.find? fun l')]),
    ('place-fails-but-places', 'an order that is short is placed anyway, with the error',
     [('| some k => (st, .error s!"not enough {k}")',
       '| some k => (setOrder st o { ord with status := .placed }, .error s!"not enough {k}")')]),
    ('ship-keeps-reserved', 'ship does not end the reservation',
     [('''            stock := fun k => st.stock k - demand ord.lines k,
            reserved := fun k => st.reserved k - demand ord.lines k }''',
       '''            stock := fun k => st.stock k - demand ord.lines k,
            reserved := fun k => st.reserved k }''')]),
    ('ship-keeps-stock', 'ship does not take what leaves from the stock',
     [('stock := fun k => st.stock k - demand ord.lines k,', 'stock := fun k => st.stock k,')]),
    ('ship-draft', 'ship also ships a draft',
     [('if ord.status ≠ .placed then', 'if ord.status = .shipped ∨ ord.status = .cancelled then')]),
    ('ship-stays-placed', 'a shipped order stays placed',
     [('setOrder st o { ord with status := .shipped }', 'setOrder st o { ord with status := .placed }')]),
    ('cancel-keeps-reserved', 'cancelling a placed order does not end its reservation',
     [('''        ({ setOrder st o { ord with status := .cancelled } with
            reserved := fun k => st.reserved k - demand ord.lines k }''',
       '''        ({ setOrder st o { ord with status := .cancelled } with
            reserved := fun k => st.reserved k }''')]),
    ('cancel-shipped', 'cancel also cancels a shipped order',
     [('| s => (st, .error s!"order {o} is {s.name}")', '| _ => (setOrder st o { ord with status := .cancelled }, .ok "")')]),
    ('cancel-draft-refused', 'cancel refuses a draft',
     [('| .draft => (setOrder st o { ord with status := .cancelled }, .ok "")', '| .draft => (st, .error s!"order {o} is draft")')]),
    ('add-to-placed', 'add also adds to a placed order',
     [('else if ord.status ≠ .draft then', 'else if ord.status = .shipped ∨ ord.status = .cancelled then')]),
    ('add-no-merge', 'add makes a second line of the same SKU',
     [("| (k, q') :: ls, s, q => if k = s then (k, q' + q) :: ls else (k, q') :: addLine ls s q",
       "| (k, q') :: ls, s, q => (k, q') :: addLine ls s q")]),
    ('add-replaces', 'add to a line that there is replaces its quantity',
     [("(k, q' + q) :: ls", "(k, q) :: ls")]),
    ('add-unknown-product', 'add takes a product that does not exist',
     [('if !st.known s then (st, .error s!"no product {s}")\n      else if ord.status',
       'if false then (st, .error s!"no product {s}")\n      else if ord.status')]),
    ('receive-unknown', 'receive takes a product that does not exist',
     [('else if !st.known s then (st, .error s!"no product {s}")\n    else ({ st with stock',
       'else if false then (st, .error s!"no product {s}")\n    else ({ st with stock')]),
    ('receive-all', 'receive adds to every product',
     [('stock := fun k => if k = s then st.stock k + q else st.stock k', 'stock := fun k => st.stock k + q')]),
    ('order-number', 'order writes the number of the next order',
     [('.ok s!"order {st.next}"', '.ok s!"order {st.next + 1}"')]),
    ('product-resets', 'giving a product again sets its stock to zero',
     [('({ st with known := fun k => k == s || st.known k }, .ok "")',
       '({ st with known := fun k => k == s || st.known k, stock := fun k => if k = s then 0 else st.stock k }, .ok "")')]),
]

# Not a bug but a test of the specification: a shop that does nothing, and
# answers ok to everything.
NOTHING = ('does-nothing', 'every command answers ok and changes nothing',
           [('def step (st : State) : Cmd → State × Reply\n',
             'def step (st : State) (_ : Cmd) : State × Reply := (st, .ok "")\n\ndef stepOld (st : State) : Cmd → State × Reply\n')])

# Two mutants break a proof script but not the property it proves: the tactics
# were written for the original code. These one-line repairs of Shop/Proofs.lean
# make all five proofs check again on the mutant, which shows that the mutant
# still satisfies the whole specification.
REPAIRS = {
    'place-names-last': [('    have := h l hl\n', '    have := h l (List.mem_reverse.mpr hl)\n')],
    'cancel-draft-refused': [('''    · rename_i hd
      have hp := placedDemand_set h.fresh ho { ord with status := .cancelled }
      refine ⟨fresh_set h ho _, h.le, fun k => ?_⟩
      have := hp k
      simp only [term, hd, reduceCtorEq, ite_false, Nat.add_zero] at this
      show st.reserved k = _
      rw [h.placed k, this]
''', '    · exact h\n')],
}
