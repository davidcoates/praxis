# The Praxis language

A reference for the language as implemented. Planned features are in `IDEAS.md`.

## Programs

A program is a sequence of declarations. To run, it must define `main : () -> ()`, which may be a function or a value of
that type (`main = compose (f, g)`).

Declarations are processed in order, and a name must be declared before it is used, except within a `rec` block.

## Lexical structure

### Comments

`--` starts a comment that runs to the end of the line, when the character after `--` is not a symbol character (so
`-->` is an operator).

### Identifiers

- Variables start with a lower-case letter; constructors, types and type synonyms with an upper-case letter.
- The remaining characters are letters, digits, `_` and `'`.
- A type variable may be prefixed by a flavour: `&r`, `?v` or `!a` (see Types).

### Symbols

Operator names are sequences of `! # $ % & * + / < = > ? @ \ ^ | - ~ : [ ] .`. The characters `{ } ( ) , _` and `` ` ``
are always separate tokens.

### Keywords

```
read in if then else using datatype cases case of where do forall let operator switch rec defer seq
Type Ref View Clone Drop Copy Capture Integral
: = \ -> @
```

`boxed`, `unboxed`, `left`, `right`, `associative`, `precedence`, `above`, `below` and `equal` are keywords only where
they are expected (in datatype and operator declarations).

### Literals

- **Integers** are decimal, with no sign. `f -1` is the subtraction `f - 1`; `f (-1)` applies `f` to `-1`.
- **Characters** are written `'c'`, **strings** `"..."`, both in UTF-8.
- **Escapes**, in characters and strings: `\0 \a \b \f \n \r \t \v \" \' \\`, and `\u{..}` for any code point, in
  hexadecimal up to `10ffff`. In strings, `\&` is the empty string.
- **Booleans** are `True` and `False`.

### Layout

Blocks are delimited by indentation alone. A line indented further than the previous line opens a block, a line at the
same indentation starts the next item, and a line indented less closes the block. Any construct that takes a block
(`do`, `case`, `cases`, `switch`, `where`, `rec`, operator rules) uses the same rule.

An expression therefore can not continue on the next line, even inside brackets, and a closing bracket does not close a
block. There is no explicit `{ ; }` syntax.

## Declarations

### Terms

```
f : I32 -> I32
f x = x + 1
```

- A signature is optional, but a polymorphic term needs one: types without a signature are not generalized.
- Arguments are patterns. `f p1 p2 = e` is `f = \p1 -> \p2 -> e`.
- A variable must be declared before it is used. A later declaration of the same name shadows the earlier one.

### `cases`

`cases` is a function that matches its argument:

```
sign : I32 -> I32
sign = cases
  0 -> 0
  n -> if n < 0 then -1 else 1
```

### `where`

```
f x = g x where
  k = 1
  g y = y + k
```

- The bindings are values or functions, including polymorphic functions with signatures.
- They are in scope in the body and in the bindings after them. They are not recursive: a binding refers to earlier
  bindings and the enclosing scope only.
- Inner names shadow outer ones.

### `rec`

Recursive terms and data types are declared in a `rec` block (`rec` followed by a block, or by one declaration on the
same line).

```
rec
  is_even = cases
    0 -> True
    n -> is_odd (n - 1)

  is_odd = cases
    0 -> False
    n -> is_even (n - 1)
```

- Within the block, declarations can refer to each other in any order.
- Every declaration in the block must be recursive (directly or through the others), and a recursive term must be a
  function.
- A block can mix polymorphic and monomorphic members, and terms and data types.

### Data types

```
datatype Color = Red | Green | Blue
datatype Box a = Box a
rec datatype List a = Nil () | Cons (a, List a)
```

- A constructor takes no argument or exactly one, which can be a tuple: `Rect (I32, I32)`.
- `datatype boxed` stores values on the heap and `datatype unboxed` inline. The default is `unboxed`, and `boxed` in a
  `rec` block.
- A recursive data type must be boxed, unless every recursion goes through an indirection such as `Array` or a
  function type.
- Type parameters may have flavours: `datatype Box &v !a = Box &v !a`.

### Type synonyms

```
using Size = USize
```

- A synonym has no parameters. Its body is checked where it is declared, and every later use is replaced by it.
- Synonyms share one namespace with data types and the built-in types: reusing a type name is an error.

### Operators

An operator is syntax for a named function, declared with holes `_` for its operands:

```
operator (_ + _) = add where
  left associative

operator (_ * _) = multiply where
  left associative
  precedence above (_ + _)

operator (- _) = negate where
  precedence above (_ * _)
```

- The holes decide the fixity: infix `(_ op _)`, prefix `(op _)`, postfix `(_ op)` or closed `(op1 op2)`. An operator
  can have several parts with holes between them, as in `(_ [ _ ] <- _)`. Two holes may not be adjacent.
- Only infix operators can be `left` or `right` associative. Without associativity, an infix operator can not be
  chained without brackets.
- Precedence is declared relative to an existing operator: `above`, `below` or `equal`. The relation is transitive and
  must be acyclic.
- An ambiguous expression is an error.

## Expressions

| Form | Meaning |
|---|---|
| `f x` | application (left-associative: `f g x` is `(f g) x`) |
| `\p -> e` | function |
| `let p = e1 in e2` | binding |
| `if c then e1 else e2` | `c : Bool` |
| `case e of` alternatives | match `e` against patterns in turn |
| `cases` alternatives | function matching its argument |
| `switch` alternatives `c -> e` | the first alternative whose condition holds |
| `do` statements | sequencing |
| `read x in e` | `x` as a reference within `e` (see Ownership) |
| `&x` | in an argument, `read x in` around the application |
| `e1 seq e2` | evaluate `e1`, then `e2`, giving `e2` |
| `e1 defer e2` | evaluate `e1`, then `e2`, giving `e1` |
| `e : T` | type signature |
| `(e1, e2)`, `()` | tuples, unit |
| `e where` bindings | local bindings |

- A `do` block is a sequence of expressions and `let p = e` statements, and must end in an expression.
- `&x` can only appear at the top of an argument (or within a tuple or signature there), and the same variable can not
  also be used directly in that argument.
- `read`, `\`, `if`, `let`, `case`, `cases`, `switch` and `do` extend as far to the right as possible.
- `seq` binds more tightly than `defer`, and both are right-associative.

## Patterns

| Pattern | Matches |
|---|---|
| `x` | anything, binding `x` |
| `_` | anything (the value is dropped) |
| `0`, `-1`, `'c'`, `True` | a literal (strings are not allowed) |
| `(p1, p2)`, `()` | tuples, unit |
| `C`, `C p` | a constructor, with its argument |
| `x@p` | `p`, binding the whole value to `x` as well |

- The variables of a pattern must be distinct.
- `x@p` on a value that is not `Copy` is allowed only if `p` binds no variables (holes are fine).

## Types

| Type | Meaning |
|---|---|
| `I32`, `List a` | type constructor, applied to arguments (left-associative) |
| `a -> b` | function |
| `(a, b)`, `()` | tuple, unit. `(a, b, c)` is `(a, (b, c))`, for values and patterns too |
| `&r a` | reference with lifetime `r` |
| `?v a` | view: either a reference or the value itself |
| `@ a` | the identity view, `a` itself |
| `{?v, &r} a` | a set of views |

### Type variables and flavours

| Variable | Ranges over |
|---|---|
| `a` | types |
| `!a` | types that are not references |
| `&r` | references |
| `?v` | views (a reference or the identity) |

A flavoured variable is written with its flavour wherever it is used.

### Quantified types

```
f : forall a b | a : Copy, b : Drop. (a, b) -> (a, a)
```

- Every variable must be used in the type.
- Constraints follow `|`, separated by commas. A constraint is `T : C` for a class `C` and any type `T`, e.g.
  `?v List a : Drop`.

### Classes

| Class | Instances |
|---|---|
| `Copy` | values that can be implicitly copied: integers, `Bool`, `Char`, `()`, functions, references, and tuples and unboxed data types whose components are `Copy` |
| `Drop` | values that can be implicitly discarded: every type, except one containing a type variable not constrained to `Drop` or `Copy` |
| `Capture` | values a function can capture: as `Copy`, but not references |
| `Integral` | the integer types |

### Built-in types

| Type | |
|---|---|
| `I8`, `I16`, `I32`, `I64`, `ISize` | signed integers (`ISize` is 64 bits) |
| `U8`, `U16`, `U32`, `U64`, `USize` | unsigned integers (`USize` is 64 bits) |
| `Bool`, `Char`, `()` | |
| `String` | an owned string |
| `Array a` | an owned array |
| `Option a` | `Some a` or `None`, declared in the prelude |

## Ownership

- **Every variable must be used** at least once on some path, or the program is rejected. Use `_` to discard a value.
- A value that is not `Copy` is used **at most once** on every path. A path that does not use it drops it, which
  requires `Drop`.
- **`read x in e`** makes `x` a reference `&r T` within `e`, without consuming it. `x` must be used in `e`, can not be
  read after it has been used, and the type of `e` must not mention `r`, so the reference can not escape.
- A reference to a `Copy` type is the value itself.
- Matching through a reference gives references to the parts. Matching a value through a view gives views of the parts.
- **Globals** (top-level values) are immutable and never consumed: every use is a read with the lifetime `'static`.
- **Functions** capture only `Capture` values: no references, and no values that are not `Copy`.
- A string literal is a `?v String`, so it can be used as a reference or as an owned string.

## Integers

- An integer literal must fit its type. An unconstrained literal is an `I32`.
- Arithmetic wraps around on overflow.
- There is no division.
- The comparison operators work on integers only.

## Inbuilt functions

| Function | Type |
|---|---|
| `add`, `subtract`, `multiply` | `forall a \| a : Integral. (a, a) -> a` |
| `negate` | `forall a \| a : Integral. a -> a` |
| `eq`, `neq`, `lt`, `gt`, `lte`, `gte` | `forall a \| a : Integral. (a, a) -> Bool` |
| `not` | `Bool -> Bool` |
| `and`, `or` | `(Bool, Bool) -> Bool` |
| `compose` | `forall a b c. (b -> c, a -> b) -> a -> c` |
| `const` | `forall a b \| a : Capture, b : Drop. a -> b -> a`, declared in the prelude |
| `copy` | `forall a \| a : Copy. a -> a` |
| `drop` | `forall a \| a : Drop. a -> ()` |
| `new_array` | `forall a. (USize, () -> a) -> Array a`, calling the function once per element |
| `at_array` | `forall &r a. (&r Array a, USize) -> &r a` |
| `len_array` | `forall &r a. &r Array a -> USize` |
| `set_array` | `forall a. (Array a, USize, a) -> Array a`, dropping the element it replaces |
| `get_int` | `forall a \| a : Integral. () -> a` |
| `put_int` | `forall a \| a : Integral. a -> ()`, followed by a newline |
| `get_str` | `() -> String`, the rest of the input |
| `get_line` | `() -> Option String`, a line without its newline, or `None` at the end of the input |
| `put_str`, `put_str_ln` | `forall &r. &r String -> ()` |
| `print` | `forall &r a. &r a -> ()`, followed by a newline |

`get_int` reads one line holding optional whitespace, an optional `+` or `-`, and decimal digits.

### Operators

From the tightest binding:

| Operator | Function | Associativity | Precedence |
|---|---|---|---|
| `_ [ _ ]` | `at_array` | | above `-` and `!` |
| `- _` | `negate` | | above `*` |
| `! _` | `not` | | above `==` and `&&` |
| `_ . _` | `compose` | right | below `[ ]` |
| `_ * _` | `multiply` | left | above `+` |
| `_ + _`, `_ - _` | `add`, `subtract` | left | |
| `_ == _`, `_ != _`, `_ < _`, `_ > _`, `_ <= _`, `_ >= _` | `eq`, `neq`, `lt`, `gt`, `lte`, `gte` | | below `+`, above `&&` |
| `_ && _` | `and` | left | |
| `_ \|\| _` | `or` | left | below `&&` |
| `_ [ _ ] <- _` | `set_array` | | below `\|\|` and `.` |

Two operators can be mixed without brackets only if a chain of declared relations orders them.

## `print`

| Value | Printed as |
|---|---|
| integers | decimal |
| `Bool` | `True`, `False` |
| `Char` | `'c'`, with escapes |
| `String` | `"..."`, with escapes |
| `()`, `(a, b)` | `()`, `(a, b)` |
| constructors | `C`, `C payload`, with parentheses around a payload that is a constructor with an argument or a negative integer: `Some (Some 3)`, `Some (-1)` |
| arrays | `[a, b]` |
| functions | `«function»` |

Characters and strings print as literals that read back as the same value: the named escapes are used where one
exists, along with an escaped quote matching the delimiter. Other control characters print as `\u{..}`, and all other
characters, including those above ASCII, print as they are.
