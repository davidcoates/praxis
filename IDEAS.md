# Ideas

Features that may be added to Praxis. Nothing here is implemented; the language as it is now is described in
`LANGUAGE.md`.

## Interfaces and instances

User-defined classes, alongside the built-in `Copy`, `Drop`, `Clone`, `Capture` and `Integral`, and using the same
constraint syntax (`forall a | a : Eq. ..`). The inbuilt comparisons and arithmetic are constrained by `Integral` and
`print` is unconstrained, as placeholders for `Eq`, `Ord`, `Num` and `Show`.

```
datatype Ordering = LT | EQ | GT deriving Eq

interface Eq a where
  eq : forall &r. (&r a, &r a) -> Bool
  eq (x, y) = not (neq (x, y))
  neq : forall &r. (&r a, &r a) -> Bool
  neq (x, y) = not (eq (x, y))
  minimal instance eq | neq

interface Ord a | a : Eq where
  compare : forall &r. (&r a, &r a) -> Ordering
  default instance Eq a where
    eq (x, y) = compare (x, y) == EQ
```

- An interface can give default methods, and say which subsets of methods are enough for an instance (`minimal`).
- A default instance of a superclass derives it from the subclass, so that an `Ord` instance also gives `Eq`.
- `deriving` generates an instance from the structure of a data type.
- Operators stay syntax for named functions, so an interface declares the function and the operator refers to it.

Interfaces over type constructors take the view as a parameter:

```
interface Functor ?v f where
  map : forall a b. (?v a -> b, ?v (f a)) -> f b

operator (_ <$> _) = map

instance forall ?v. Functor ?v List where
  map (f, l) = case l of
    Nil ()       -> Nil ()
    Cons (x, xs) -> Cons (f x, map (f, xs))
```

## Records

```
{ Con1 : Type1, Con2 : Type2, .. }
```

- Fields are ordered: `{ Con1 : x, Con2 : y }` is not `{ Con2 : y, Con1 : x }`.
- A type-level function relates a record to the tuple of its field types:
  `Tuple { Con1 : Type1, Con2 : Type2, Con3 : Type3 } = (Type1, Type2, Type3)`, with conversions `record` and
  `unrecord` between the two.
- Each field gives a lens, which needs rank-2 types:

  ```
  Con1 : forall a b | Con1 a in b. (forall ?v f | ?v f : Functor. (a -> f a) -> (b -> f b))
  ```

- Records can lower to ordinary data declarations plus monomorphization, so the backend would not change.

## Modules

- Modules that import and export terms, types and operators. The prelude, which is now a string in `src/Inbuilts.hs`,
  would be a module.
- Qualified names, including for operators used as functions: `Prelude.Num.(_ + _) (4, 2)`. The infix form of an
  operator can not be qualified.

## Layout

The layout rule (see `LANGUAGE.md`) does not let an expression continue on the next line, or a closing bracket close a
block. Two ways to change it:

- Join lines inside brackets, as Python does. Cheap, but a block inside brackets, such as `(case x of ..)`, then needs
  another rule.
- Open blocks only after layout keywords, and close an implicit block when the next token can not continue it, as
  Haskell does. Allows both, but changes how every program is tokenized.
