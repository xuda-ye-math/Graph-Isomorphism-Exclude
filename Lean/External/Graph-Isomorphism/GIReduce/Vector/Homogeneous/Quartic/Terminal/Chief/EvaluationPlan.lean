module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Evaluation
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Plan

@[expose] public section

/-!
# The ordered table with prime-field mixed calls

The original coefficient field remains available to recover the scalar
on the label space. Only the line test passes to the prime field.
Consequently both types of caller can use one mixed subroutine with
the singleton scalar basis.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches.Mixed GI.Primitive
open GI.Faithful GI.Tables Module

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}

namespace Action.LocalModel

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ)
    [DecidableEq P] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ) (h : D.formal.Respects)

def evaluationEntry (hn : finrank F V ≤ N.action.weight^4) (x : N.VectorPair) :
    C.Local x i (budget N.action.weight ℓ k) := by
  let z := D.formal.evaluationRelativeEntry e hl hd h x
  refine ⟨z.reply,z.exact,z.short,z.work,z.bound.trans ?_⟩
  rw [finrank_eq_card_basis D.formal.basis,Fintype.card_fin] at hn
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hn
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_log_of_pow_le (by decide) D.positions) _))

end Action.LocalModel
end GI.Vector.Affine.Frame.Coordinate.Chart

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]

def Family.evaluationUncompressed [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (A : Family (N.actionOver F)) (hk : Fintype.card A.I ≤ N.action.weight^4)
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (models : ∀ i, (A.actionOver (A.chart_limit hk) i).LocalModel ℓ)
    (hm : ∀ i, (models i).Respects)
    (setup : ℕ) (hz : setup ≤ rosterBound N.action.weight ℓ) : LocalTable N ℓ k where
  plan := {
    chart := A.chartOver (A.chart_limit hk)
    setup := setup
    limit := hz.trans (le_max_left _ _)
    localSolve x i := by
      have h := A.dimension (A.numbering i)
      rw [N.powerOver_dimension F hs hn] at h
      let z := (models i).evaluationEntry e hl hd (hm i) h x
      exact ⟨z.reply,z.exact,z.short,z.work,z.bound.trans (le_max_right _ _)⟩ }
  setup := hz
  rows := hk
  exact x := (A.projectionOver (A.chart_limit hk)).matching x

end GI.Vector.Coordinates
