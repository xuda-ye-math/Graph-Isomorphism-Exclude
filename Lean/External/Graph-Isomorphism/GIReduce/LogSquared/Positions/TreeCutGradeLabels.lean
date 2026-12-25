module

public import GIReduce.LogSquared.Positions.TreeCutGradeAlign

@[expose] public section

/-!
# Recover all labels of an aligned layer from a single corrected orbit
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]

theorem corrected_onto : Function.Surjective (forgetCorrection M) := by
  intro g
  have he := congrArg (fun X => M.action.move X g) M.aligned
  change M.action.move (M.left ⊔ M.band) g = M.action.move ⊤ g at he
  rw [M.action.move_top,M.action.move_sup,M.stable,M.cyclic,M.action.move_span] at he
  obtain ⟨a,ha⟩ := band_align M _ he
  exact ⟨realizeCorrection M g a ha,rfl⟩

theorem corrected_labels (w : bandFibre M)
    (hw : Submodule.span Cᵐᵒᵖ {w.val} = M.right) :
    {g | ∃ h, forgetCorrection M h = g ∧ (correctedAction M).act (bandPoint M) h = w} =
      M.labels := by
  ext g
  rw [Set.mem_ofPred_eq,corrected_iff,← unit_span (F := F),hw]
  change _ ↔ M.action.move M.left g = M.right
  rw [M.cyclic,M.action.move_span]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {J : Type}
    (b : J → Component p G) (r : List J) (hr : ∀ i, i ∈ r)
    (T : ∀ i, RightAction (correctedGroup M) (arrayOf (b i)))
    (hi : Isolates (forgetCorrection M) b T)
    (σ : G → correctedGroup M) (hσ : Function.RightInverse σ (forgetCorrection M))
    (rep : ∀ i m g, (T i).act m (σ g) = rawMove (b i).A (b i).u (b i).a (b i).d m g)
    (kernel : ∀ i m n, n ∈ pureOrbit m ↔ ∃ h ∈ (forgetCorrection M).ker, (T i).act m h = n)
    (read : bandFibre M → ∀ i, arrayOf (b i))
    (equiv : ∀ v h i, read ((correctedAction M).act v h) i = (T i).act (read v i) h)
    (w : bandFibre M) (hw : Submodule.span Cᵐᵒᵖ {w.val} = M.right)
    (hx : ∀ i, read (bandPoint M) i = (b i).m) (hy : ∀ i, read w i = (b i).n)
    (translations : ∀ v z, read v = read z →
      ∃ k ∈ (forgetCorrection M).ker, (correctedAction M).act v k = z)

omit [Algebra (ZMod p) F] in
include hr hi hσ rep kernel equiv hw hx hy translations in
theorem grade_exact : componentsSet b r = M.labels :=
  (joint_components (forgetCorrection M) b T hi σ hσ rep kernel r hr).trans
    ((lift_joint (forgetCorrection M) b T (correctedAction M) read equiv
      (bandPoint M) w hx hy translations).trans (corrected_labels M w hw))

end Cut

end Mixed
end GI.LogSquared.Positions
end

