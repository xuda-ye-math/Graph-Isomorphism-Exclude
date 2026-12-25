module

public import Isomorphism.LogSquared.FrameRAM.FactorInverse

@[expose] public section

/-! # Install the normalized chart on the semisimple quotient used by every ticket -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Reduction
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

theorem finiteResidue (A : Type) [Ring A] [Finite A] : Finite (A ⧸ Ring.jacobson A) :=
  Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson A))
attribute [local instance] finiteResidue

abbrev reducedBasis := (Computed.semisimple b (Double.Base.prime p)).2
abbrev plan := (layouts (reducedBasis b)).some

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {σ : G → A ≃+* A}
    (H : Law σ N)

theorem positive (j : Index (reducedBasis b)) : NeZero ((plan b).degree j) :=
  ⟨(Module.finrank_pos (R := (plan b).K j) (M := (plan b).Space j)).ne'⟩

include H in
def presentation : Presentation p σ N := by
  letI := positive b
  let e := (plan b).grid
  let L := H.reduced e
  let C := through (plan b).K (plan b).degree L
  refine ⟨_,C.install p,_,e,fun _ _ _ h => Blocks.Motion.factor L
    (FieldAction.hit_iff.mp h),?_,?_⟩
  · intro i j g h x
    exact (factor_apply L (FieldAction.hit_iff.mp h) (project e x)).trans
      (congrFun (reduced_apply e (σ g) x) j)
  · exact fun _ _ _ h => factor_scalar L (FieldAction.hit_iff.mp h)

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
