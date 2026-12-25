module

public import GIReduce.LogSquared.Positions.TreeCutTopOrigin

@[expose] public section

/-!
# The corrected group acts on the projected band independently of lifts
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)
variable [Finite F] [Finite G]
variable (o : Origin M)

theorem top_respects {v w : bandFibre M} (h : topRead M o v = topRead M o w)
    (g : correctedGroup M) :
    topRead M o ((correctedAction M).act v g) = topRead M o ((correctedAction M).act w g) := by
  rw [top_equal] at h ⊢
  obtain ⟨a,ha⟩ := g.property.1
  change g.val.2.symm w.val - g.val.2.symm v.val ∈ Blocks.Sections.cut M.band
  rw [ha,ha,← smul_sub,← map_sub]
  exact Submodule.smul_mem _ _ ((M.action.stable_cut M.stable g.val.1).le ⟨_,h,rfl⟩)

structure OriginLift where
  lift : bandImage M → bandFibre M
  right : Function.RightInverse lift (topRead M o)

variable (l : OriginLift M o)

def topMove (x : bandImage M) (g : correctedGroup M) :=
  topRead M o ((correctedAction M).act (l.lift x) g)

theorem top_move_read (v : bandFibre M) (g : correctedGroup M) :
    topMove M o l (topRead M o v) g = topRead M o ((correctedAction M).act v g) :=
  top_respects M o (l.right _) g

def topAction : RightAction (correctedGroup M) (bandImage M) where
  act := topMove M o l
  act_one x := by rw [topMove,RightAction.act_one,l.right x]
  act_mul x g h := by
    obtain ⟨v,rfl⟩ := top_onto M o x
    rw [top_move_read,top_move_read,top_move_read,RightAction.act_mul]

def sectionLift (s : bandImage M → M.band) (hs : Function.RightInverse s (bandProjection M)) :
    OriginLift M o where
  lift x := ⟨(s (x - o.project M.point)).val + M.point,by
    change _ + _ - _ ∈ M.band
    rw [add_sub_cancel_right]
    exact Subtype.property _⟩
  right x := by
    change o.project ((s (x - o.project M.point)).val + M.point) = x
    rw [map_add,o.onBand,hs _,sub_add_cancel]

end Cut

end Mixed
end GI.LogSquared.Positions
end

