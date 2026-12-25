module

public import GIReduce.LogSquared.Positions.TreeDualDetectNative

@[expose] public section

/-!
# Uniform recognition on the chosen semisimplification
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] (hi : Injective σ)

variable [Finite F] [Finite G] {r : ℕ} (hw : inheritedWidth F V ≤ r)
    (main : CFSG)

open GI.Abelian.Heavy GI.LogSquared.Models

variable [IsSemisimpleModule (Family.algebra σ) V]
    {p : ℕ} [CharP F p] [Fact p.Prime] (c : CoverFacts)

attribute [local instance] alone_finite idle_solvable

open GI.Service

include hi hw main c in
theorem Detect.high (h : highThreshold ≤ r) : Nonempty (Detect.Recognized G p r) := by
  classical
  let t := Classical.choice (ChiefSeries.exists_for (⊤ : Subgroup G))
  let q := QuotientGroup.mk' t.intersection
  have hq : Group.IsSolvable q.ker := by
    rw [show q.ker = t.intersection from QuotientGroup.ker_mk' _]
    infer_instance
  exact Detect.from_quotient σ hi hw q (QuotientGroup.mk'_surjective _)
    (RadicalFree.quotient _ (fun K _ _ => t.le_intersection K)) main c h

include hw main c in
omit [IsSemisimpleModule (Family.algebra σ) V] [Finite V] in
theorem Detect.graded (a : Graded σ p) (h : highThreshold ≤ r) :
    Nonempty (Detect.Recognized a.τ.range p r) := by
  have := Graded.faithful_semisimple σ a
  let _ : Finite a.τ.range := Finite.of_surjective _ a.τ.rangeRestrict_surjective
  exact Detect.high a.τ.range.subtype a.τ.range.subtype_injective
    ((Graded.width σ a).trans_le hw) main c h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end
