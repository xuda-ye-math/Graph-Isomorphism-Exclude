module

public import GIReduce.LogSquared.Positions.TreeCutCornerMoves

@[expose] public section

/-!
# Uncorrected labels commute with the full product ring on the projected band
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
open GI.FiniteAlgebra.Transport Blocks.Sections
variable {G : Type} [Group G] [Algebra F A] (M : Layer A F G)
    (c : RingChart F (allowed M))
variable [Module (frameRing c.b) (bandImage M)]
    (he : ∀ (a : A) (v : bandImage M), (c.π a : frameRing c.b) • v = a • v)
    (h : Untwisted M)

def uncorrected (g : G) : bandImage M ≃+ bandImage M :=
  ((bandCover M).act g).toAddEquiv

include he h in
theorem uncorrected_commute (g : G) (a : frameRing c.b) (v : bandImage M) :
    uncorrected M g (a • v) = a • uncorrected M g v := by
  obtain ⟨r,rfl⟩ := c.onto a
  rw [he,he]
  exact band_commute M h g r v

include he in
theorem uncorrected_unit (g k : G) :
    ∃ a : frameRing c.b, ∀ v, uncorrected M (g*k) v = a • uncorrected M k (uncorrected M g v) := by
  obtain ⟨a,ha⟩ := (bandCover M).unit g k
  refine ⟨c.π a.val,fun v => ?_⟩
  rw [he]
  exact ha v

omit [Module (frameRing c.b) (bandImage M)] in
include h in
theorem choose_triangles (a : G → Aˣ)
    (ha : ∀ g, (a g).val • M.action.act g M.point ∈ bandFibre M) (i : Fin c.n) (g : G) :
    ∃ t : Triangular (c.b i).E (c.b i).R (c.b i).W, IsTriangle (c.π (a g).val i) t :=
  triangular_unit (Units.map (componentMap c.π i).toMonoidHom (a g))
    (preserves_first M h g (a g) (ha g) c i)

end Cut

end Mixed
end GI.LogSquared.Positions
end

