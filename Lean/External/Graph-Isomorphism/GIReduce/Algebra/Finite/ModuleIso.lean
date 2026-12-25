module

public import GITheory.Algebra.Finite.Intertwiners
public import GIReduce.Algebra.Finite.Conjugacy
public import GIReduce.Algebra.Finite.Centralizer

@[expose] public section

/-!
# Deciding module isomorphism on a tuple of generator actions

This connects the centralizer equations, radical algorithm, quotient
coordinates, partial inverses, and finite-ring cancellation into a single
witness-producing procedure. The only basis inputs are the given field
and module bases. Both modules may have dimension zero.
-/

noncomputable section

namespace GI.FiniteAlgebra.Intertwiner

open Module

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
  {k n m t : ℕ} (d : Basis (Fin k) (ZMod p) F)

section Conjugacy

variable {B : Type*} [Ring B] [Algebra F B] (b : Basis (Fin n) F B)

def compareProjections (e f : B) : Option B := by
  let := b.equivFun.injective.decidableEq
  let : Algebra (ZMod p) B := Algebra.compHom B (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Cut.conjugacy d b e f

theorem compareProjections_spec {e f : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hc : e+f=1) :
    ((compareProjections d b e f).isSome ↔ Cut.Conjugate e f) ∧
    ∀ u, compareProjections d b e f = some u → IsUnit u ∧ u*e=f*u := by
  let := b.equivFun.injective.decidableEq
  let : Algebra (ZMod p) B := Algebra.compHom B (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨Cut.conjugacy_iff d b he hf hc,fun _ => Cut.conjugacy_some d b he hf hc⟩

structure Answer (B : Type*) [Ring B] (e f : B) where
  result : Option B
  found : result.isSome ↔ Cut.Conjugate e f
  valid : ∀ u, result = some u → IsUnit u ∧ u*e=f*u

def compareAnswer {e f : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hc : e+f=1) : Answer B e f :=
  ⟨compareProjections d b e f, (compareProjections_spec d b he hf hc).1,
    (compareProjections_spec d b he hf hc).2⟩

end Conjugacy

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    (b : Basis (Fin n) F V) (c : Basis (Fin m) F W)
    (g : Fin t → End F V) (h : Fin t → End F W)

def ambientBasis : Basis (Fin ((n+m)*(n+m))) F (End F (V × W)) :=
  ((b.prod c).reindex finSumFinEquiv).end.reindex finProdFinEquiv

def commutantBasis : Basis (Fin (centralRows (ambientBasis b c) (diagonal g h)).length) F
    (commutant g h) :=
  centralBasis (ambientBasis b c) (diagonal g h)

include b c in
theorem commutant_dimension :
    finrank F (commutant g h) ≤ (n+m)^2 := by
  rw [finrank_eq_card_basis (commutantBasis b c g h), Fintype.card_fin, pow_two]
  exact (centralRows_correct (ambientBasis b c) (diagonal g h)).1

def answer : Answer (commutant g h) (left g h) (right g h) :=
  compareAnswer d (commutantBasis b c g h) (left_idem g h) (right_idem g h) (complement g h)

def findIso : Option (V →ₗ[F] W) := (answer d b c g h).result.map (block g h)

omit [DecidableEq F] in
theorem answer_some (a : Answer (commutant g h) (left g h) (right g h))
    {T : V →ₗ[F] W} (ht : a.result.map (block g h) = some T) : Valid g h T := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨hi,hc⟩ := a.valid z hz
  exact block_valid g h hi hc

theorem findIso_some {T : V →ₗ[F] W} (ht : findIso d b c g h = some T) : Valid g h T :=
  answer_some g h (answer d b c g h) ht

theorem findIso_iff : (findIso d b c g h).isSome ↔ ∃ T : V →ₗ[F] W, Valid g h T := by
  rw [findIso, Option.isSome_map, (answer d b c g h).found, conjugate_iff]

theorem findIso_correct :
    match findIso d b c g h with
    | none => ¬∃ T : V →ₗ[F] W, Valid g h T
    | some T => Function.Bijective T ∧ ∀ i v, T (g i v) = h i (T v) := by
  cases he : findIso d b c g h with
  | none => rw [← findIso_iff d b c g h, he]; simp
  | some T => exact findIso_some d b c g h he

end GI.FiniteAlgebra.Intertwiner
