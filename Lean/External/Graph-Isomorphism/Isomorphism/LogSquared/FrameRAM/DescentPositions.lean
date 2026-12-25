module

public import Isomorphism.LogSquared.FrameRAM.DescentPad
public import Isomorphism.LogSquared.FrameRAM.SurviveWeight

@[expose] public section

/-! # Identify a descendant mask using original positions -/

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
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

abbrev positions {b : Sheet} (l : List b.node.v.P.I) :=
  Survive.order l b.B

theorem hits (p : b.node.Model) (l : List b.node.v.P.I)
    (h : ∀ j, j ∈ l) (n : l.Nodup)
    (C : Finset (c.child p).v.P.I) (j : Fin l.length) :
    l.get j ∈ expand (b := b) C ↔
      ∃ k : Fin (positions (b := b) l).length,
        (positions (b := b) l).get k ∈ C ∧ (Survive.old l b.B k).val = j.val := by
  constructor
  · intro e
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp e
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (Survive.full l b.B h i)
    refine ⟨k,?_,?_⟩
    · rw [hk]; exact hi
    exact congrArg Fin.val (n.get_inj_iff.mp
      ((Survive.index l b.B k).symm.trans ((congrArg Subtype.val hk).trans he)))
  rintro ⟨k,hk,he⟩
  exact Finset.mem_image.mpr ⟨_,hk,(Survive.index l b.B k).trans (congrArg l.get (Fin.ext he))⟩

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
