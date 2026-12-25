module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Node
public import GIReduce.Position.Batches.Evaluation.Context

@[expose] public section

/-!
# Evaluation nodes over a smaller field

The ambient position group, its presentation and the stabilizer map
are unchanged. Both ordered bases are explicit inputs. The local action
on the new module only uses the conjugation action on endomorphisms.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open Module

structure Bases (k F V : Type) [Field k] [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V] where
  n : ℕ
  m : ℕ
  vectors : Basis (Fin n) k (End F V →ₗ[k] V)
  coefficients : Basis (Fin m) k (Coefficients k V)

/-- Lexicographic order induced by the two input bases. For a matrix
the output index comes first, followed by the input index. -/
def ordered {k F V : Type} [Field k] [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
    {e n : ℕ} (a : Basis (Fin e) k F) (b : Basis (Fin n) F V) : Bases k F V :=
  let u := (a.smulTower b).reindex finProdFinEquiv
  let r := (a.smulTower (b.end.reindex finProdFinEquiv)).reindex finProdFinEquiv
  { n := e * n * (e * (n*n))
    m := e * n * (e * n)
    vectors := (r.linearMap u).reindex finProdFinEquiv
    coefficients := (u.end.reindex finProdFinEquiv).map (MulOpposite.opLinearEquiv k) }

end GI.Position.Batches.Evaluation

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module
open scoped GI.Position.Batches.Evaluation

variable {p d t ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι}
    {K : Subgroup (C.labels.stabilizer i)} (D : A.Formal K Y t)
    {B : Type} [Field B] [Algebra B F] [Module B V] [IsScalarTower B F V]
    (b : Evaluation.Bases B F V)

def evaluationNode (v w : V) (g : C.labels.stabilizer i) : Node.{0} G ι Y.Point B t where
  X := X
  A := Y
  L := D.map.range
  finiteL := Finite.of_surjective _ D.onto
  η := D.map.range.subtype
  R := D.presentation
  V := End F V →ₗ[B] V
  C := Evaluation.Coefficients B V
  D := Evaluation.context (Evaluation.conjugation B D.model)
  hc := fun I J hIJ a ha ha' c hc hc' =>
    Evaluation.end_commutes D.model (D.disjoint I J hIJ a ha ha' c hc hc')
  x := Evaluation.endEval B v
  y := Evaluation.endEval B (A.ρ.act g⁻¹ w)
  n := b.n
  m := b.m
  b := b.vectors
  a := b.coefficients

theorem evaluationPreimage (v w : V) (g : C.labels.stabilizer i) :
    D.φ ⁻¹' (D.evaluationNode b v w g).solutions = A.test v w K g := by
  let T : LinearRight F K V :=
    { act := fun u => A.ρ.act u.val
      act_one := A.ρ.act_one
      act_mul := fun u z => A.ρ.act_mul u.val z.val }
  exact Evaluation.end_mixed B D.model D.map T D.factor v (A.ρ.act g⁻¹ w)

theorem evaluationSame (v w : V) (g : C.labels.stabilizer i) (u : K) :
    D.φ u ∈ (D.evaluationNode b v w g).solutions ↔ u ∈ A.test v w K g :=
  Set.ext_iff.mp (D.evaluationPreimage b v w g) u

theorem evaluationGamma (v w : V) (g : C.labels.stabilizer i) (hg : GammaHat d N.G) :
    Gamma d (D.evaluationNode b v w g).initialGroup :=
  D.gamma v w g hg

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

