module

public import Isomorphism.LogSquared.FrameRAM.CoreFilter

@[expose] public section

/-! # Generate the normal join of all supported pieces of a stabilizer core -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace LocalCore
open Subgroup
open scoped _root_.Classical
variable {G : Type} [Group G]

variable {m : ℕ} (b : ℕ) (L : Subgroup G) (t : Fin m → List G)

def piece (j : Fin m) :=
  (Selection.listing (t j) b).filter fun g => decide (g ∈ L.normalCore)

def gather := compressGenerators ((List.finRange m).flatMap (piece b L t))

variable [Finite G] (small : ∀ j, Nat.card (listGroup (t j)) ≤ b)

include small in
theorem piece_iff (j : Fin m) (g : G) :
    g ∈ piece b L t j ↔ g ∈ listGroup (t j) ⊓ L.normalCore := by
  rw [piece,List.mem_filter,Selection.listing_mem _ _ (small j),decide_eq_true_eq,mem_inf]

include small in
theorem gather_eq :
    listGroup (gather b L t) = ⨆ j, listGroup (t j) ⊓ L.normalCore := by
  rw [gather,listGroup_compressGenerators]
  refine le_antisymm ((closure_le _).mpr ?_) (iSup_le fun j g hg => subset_closure ?_)
  · intro g hg
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    exact (le_iSup (fun i => listGroup (t i) ⊓ L.normalCore) j)
      ((piece_iff _ _ _ small j g).mp hj)
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,(piece_iff _ _ _ small j g).mpr hg⟩

include small in
theorem normal (h : ∀ j, (listGroup (t j)).Normal) :
    (listGroup (gather b L t)).Normal := by
  rw [gather_eq _ _ _ small]
  exact iSup_normal _

end LocalCore

end GI.LogSquared.FrameRAM
end
