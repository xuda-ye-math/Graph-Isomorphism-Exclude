module

public import Isomorphism.LogSquared.ClassRAM.Indices
public import Isomorphism.LogSquared.FrameRAM.ImageClip

@[expose] public section

/-! # Original indices of the surviving positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Survive
variable {I : Type} [DecidableEq I] (l : List I) (B : Finset I)

abbrev stays (j : Fin l.length) := decide (l.get j ∉ B)

abbrev kept := (List.finRange l.length).filter (stays l B)

def site (j : Fin (kept l B).length) : {x // x ∉ B} :=
  ⟨l.get ((kept l B).get j),of_decide_eq_true (List.mem_filter.mp (List.get_mem (kept l B) j)).2⟩

abbrev order := List.ofFn (site l B)

abbrev slot (j : Fin (order l B).length) : Fin (kept l B).length :=
  j.cast List.length_ofFn

abbrev old (j : Fin (order l B).length) := (kept l B).get (slot l B j)

theorem index (j : Fin (order l B).length) :
    ((order l B).get j).val = l.get (old l B j) := by
  simp only [order,List.get_eq_getElem,List.getElem_ofFn,site,old,slot,Fin.cast]

theorem full (h : ∀ j, j ∈ l) (x : {x // x ∉ B}) : x ∈ order l B := by
  obtain ⟨j,he⟩ := List.mem_iff_get.mp (h x.val)
  have hm : j ∈ kept l B := List.mem_filter.mpr ⟨List.mem_finRange j,
    decide_eq_true (he.symm ▸ x.property : l.get j ∉ B)⟩
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hm
  exact List.mem_ofFn.mpr ⟨k,Subtype.ext he⟩

theorem distinct (h : l.Nodup) : (order l B).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j e
  exact ((List.nodup_finRange _).filter (stays l B)).get_inj_iff.mp
    (h.get_inj_iff.mp (congrArg Subtype.val e))

end Survive

end GI.LogSquared.FrameRAM
end
