module

public import Isomorphism.LogSquared.FrameRAM.ImageAction

@[expose] public section

/-! # Lift a complete image reply together with all generators of the projection kernel -/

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

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l) (w : b.Hit)
    {x : b.Mark} (t : b.group)

structure Numbering {b : Sheet} (x : b.Mark) where
  degree : ℕ
  act : image x →* Perm degree
  faithful : Function.Injective act

namespace Numbering
variable (u : Numbering x)

abbrev lifts := Lifts.compute (atRow x) u.act (atRow_inj x) u.faithful
  (send x) (stabilizerGens D w x)

theorem all (y : image x) :
    y ∈ (listGroup (stabilizerGens D w x)).map (send x) := by
  obtain ⟨g,rfl⟩ := onto x y
  exact ⟨g,by rw [stabilizerTop]; exact Subgroup.mem_top g,rfl⟩

theorem pick (y : image x) : send x ((u.lifts D w).pick y) = y :=
  (u.lifts D w).maps y (all D w y)

def recover (r : Option (GeneratorCoset (image x))) (hr : answers r = w.required x t) :
    PairReply w x t where
  answer := (u.lifts D w).pullAnswer 1 r
  correct := by
    have univ : RightSet (listGroup (stabilizerGens D w x)) 1 = Set.univ := by
      rw [stabilizerTop]
      exact Set.eq_univ_of_forall fun _ => Subgroup.mem_top _
    have incl : answers r ⊆ (send x) '' RightSet (listGroup (stabilizerGens D w x)) 1 := by
      rw [univ,Set.image_univ,Set.range_eq_univ.mpr (onto x)]
      exact Set.subset_univ _
    refine ((u.lifts D w).pullAnswer_exact 1 r incl).trans ?_
    change _ ∩ (send x) ⁻¹' answers r = _
    rw [univ,Set.univ_inter,hr,w.preimage]

end Numbering
end Sheet

end Node

end GI.LogSquared.FrameRAM
end
