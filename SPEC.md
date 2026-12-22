# The shop

The shop of the first session of Hago's benchmark (`bench/agents/long/SPEC-1.md`), without the parsing and without prices:
its products, what there is of each, and the orders of its customers. `Shop/Types.lean` has its types and
`Shop/Impl.lean` its implementation: `step` takes a state and a command, and gives the new state and a reply,
`.ok out` or `.error why`. `State.init` is the shop with nothing.

When something is wrong, the reply is an error, and the command changes nothing. The errors of each command are tried in
the order in which they are given here. A quantity of 0 is `bad command`.

## Products

- `product SKU`: a new product, or the one there is again, which changes nothing of it.
- `receive SKU QTY`: this many more of it arrive. Error: `no product APPLE`.
- What there is of a product is its stock, and some of it may be reserved by orders. What is free is what there is and is
  not reserved.

## Orders

An order is a `draft` at first, and then `placed`, `shipped` or `cancelled`.

- `order`: a new order, with no lines. Orders are numbered 1, 2, 3... It answers `order 1`.
- `add ORDER SKU QTY`: a line more. If the order has one of that SKU, the line has this many more. Errors: `no order 7`,
  `no product APPLE`, `order 7 is placed` (the state it is in, if it is not a draft).
- `place ORDER`: what it has is reserved. Errors: `no order 7`, `order 7 is shipped` (if it is not a draft), `order 7 is empty`,
  `not enough APPLE`, for the first of its lines, in the order they were added, of which there are not that many free.
- `ship ORDER`: what it has leaves the shop, and is no longer reserved. Errors: `no order 7`, `order 7 is draft` (if it is
  not placed).
- `cancel ORDER`: a draft, or a placed order, whose reservations end. Errors: `no order 7`, `order 7 is shipped` (if it is
  neither).

A command that succeeds answers `.ok ""`, but for `order`.
