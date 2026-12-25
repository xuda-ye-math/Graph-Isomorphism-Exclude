module

public import GIReduce.LogSquared.Positions.TreeCutCornerLabels

@[expose] public section

/-!
# Existence of the exact grade for every untwisted aligned layer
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
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

omit [Module.Finite F C] [Algebra (ZMod p) F] in
theorem section_rules (h : Untwisted M) : SectionRules M := by
  intro c s inst he o σ hσ
  have lift (g : G) : ∃ a : Cᵐᵒᵖˣ, ∀ x, (σ g).val.2.symm x = a.val • M.action.act g x := by
    obtain ⟨a,ha⟩ := (σ g).property.1
    have eq : (σ g).val.1 = g := hσ g
    rw [eq] at ha
    exact ⟨a,ha⟩
  choose a ha using lift
  have hal (g : G) : (a g).val • M.action.act g M.point ∈ bandFibre M := by
    rw [← ha g]
    exact (σ g).property.2
  choose t ht using choose_triangles M c h a hal
  let δ (g : G) := o.project ((a g).val • M.action.act g M.point) -
    (a g).val • (bandCover M).act g (o.project M.point)
  have hv (v : bandFibre M) (g : G) :
      topRead M o ((correctedAction M).act v (σ g)) =
        (c.π (a g).val : frameRing c.b) • uncorrected M g (topRead M o v) + δ g := by
    change o.project ((σ g).val.2.symm v.val) = _
    rw [ha g,he]
    exact representative_affine M o g (a g) v
  refine ⟨fun i => triangularRule c.b s i (bandImage M) (uncorrected M)
    (uncorrected_commute M c he h) (uncorrected_unit M c he) (t i) δ,?_⟩
  intro i v g
  rw [hv]
  exact triangular_move c.b s i (bandImage M) (uncorrected M)
    (uncorrected_commute M c he h) (uncorrected_unit M c he) (t i) δ
    (c.π (a g).val) g (ht i g) (topRead M o v)

theorem untwisted_grade (h : Untwisted M) : Nonempty (Grade p M) :=
  grade_of_rules M (section_rules M h)

end Cut

end Mixed
end GI.LogSquared.Positions
end

