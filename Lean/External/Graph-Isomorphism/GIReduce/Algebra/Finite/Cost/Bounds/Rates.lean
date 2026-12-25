module

public import GIReduce.Algebra.Finite.Cost.Bounds.Accounting

@[expose] public section

/-!
# Combining visit charges on one and the same recursive computation

The phase consumes the dimension, family or selector computation.
The body consumes a terminal answer or a split. Keeping the two
ceilings separate allows the traversal to handle row, permutation
and preimage charges by the same proofs.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

def SmallAnswer (P : Type w) {G : Type*} (r : Option (GeneratorCoset G)) : Prop :=
  ∀ z, r = some z → z.generators.length ≤ Nat.card P * Nat.card P

def branchCap (b : ℕ) := b^29 + (b^2)^14

structure Rates (p : ℕ) [Fact p.Prime] (c : Capacity P) where
  phase : ℕ
  body : ℕ
  start : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → Fee phase
  main : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → 0 < N.dimension → Fee phase
  simple : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → N.Abelian → Fee phase
  narrow : ∀ {N : Frame.{u,v} p P} {h k}, Fits c N h → ∀ B : N.Family k,
    FamilySize c B → Fee phase
  affine : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → Affine N → N.action.Scalar → Fee body
  subspace : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → ∀ x : Rows N,
    SmallRows c x → N.action.Scalar → Fee body
  cut : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → Fee (interiorLimit c.b) →
    Fee (joinLimit c.b) → Bool → ∀ a : Option (GeneratorCoset N.G), SmallAnswer P a → Fee body
  gather : ∀ {N : Frame.{u,v} p P} {h}, Fits c N h → ∀ s ws : List N.G,
    ws.length ≤ branchCap c.b → ∀ kids : N.G → Option (GeneratorCoset (listGroup s)),
      (∀ w, SmallAnswer P (kids w)) → Fee body

namespace Rates

variable {c : Capacity P}

def total (T : Rates.{u,v} p c) := T.phase + T.body

def add (T U : Rates.{u,v} p c) : Rates.{u,v} p c where
  phase := T.phase + U.phase
  body := T.body + U.body
  start e := plus (T.start e) (U.start e)
  main e h := plus (T.main e h) (U.main e h)
  simple e h := plus (T.simple e h) (U.simple e h)
  narrow e B h := plus (T.narrow e B h) (U.narrow e B h)
  affine e x h := plus (T.affine e x h) (U.affine e x h)
  subspace e x a h := plus (T.subspace e x a h) (U.subspace e x a h)
  cut e i j b a h := plus (T.cut e i j b a h) (U.cut e i j b a h)
  gather e s ws h f hf := plus (T.gather e s ws h f hf) (U.gather e s ws h f hf)

def rows [DecidableEq P] (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := phaseLimit p c
  body := bodyLimit c
  start e := dimensionFee e
  main e h := mainFee e h
  simple e h := simpleFee e h
  narrow e B h := narrowFee e B h
  affine e x h := forAffine e x h
  subspace e x a h := forRows e x a h
  cut _ i j _ _ _ := forCut c i j
  gather _ _ _ _ _ _ := free _

end Rates
end GI.FiniteAlgebra.Dispatch.Cost
