module

public import Isomorphism.LogSquared.FrameRAM.MarkTraversal

@[expose] public section

/-! # Identify the first saved comparison with the requested row image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) (x : b.Mark) (t : b.group)


abbrev Hit.Column := Fin (w.turns D x).length

def Hit.hitAt (j : w.Column D x) :=
  b.marks.act x ((w.turns D x).get j) = b.marks.act x t

theorem Hit.hasImage : ∃ j : w.Column D x, w.hitAt D x t j := by
  obtain ⟨g,hg,e⟩ := (w.visits D x).2 t
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
  rw [Sheet.stop,RightAction.mem_stabilizer,RightAction.act_mul] at e
  exact ⟨j,(congrArg (fun y => b.marks.act y ((w.turns D x).get j)) e.symm).trans
    (b.marks.inv_act _ _)⟩

theorem Hit.firstImage :
    ∃ j : w.Column D x, w.hitAt D x t j ∧
      ∀ k : w.Column D x, k.val < j.val → ¬ w.hitAt D x t k := by
  let F := Finset.univ.filter (w.hitAt D x t)
  have hn : F.Nonempty := by
    obtain ⟨j,hj⟩ := w.hasImage D x t
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨F.min' hn,(Finset.mem_filter.mp (F.min'_mem hn)).2,?_⟩
  intro k hk he
  exact (not_le_of_gt hk) (F.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

def Hit.locate := (w.firstImage D x t).choose

theorem Hit.located : w.hitAt D x t (w.locate D x t) :=
  (w.firstImage D x t).choose_spec.1

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
