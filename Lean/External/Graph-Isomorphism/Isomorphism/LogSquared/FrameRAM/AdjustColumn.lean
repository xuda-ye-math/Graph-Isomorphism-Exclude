module

public import Isomorphism.LogSquared.FrameRAM.ReadingSection

@[expose] public section

/-! # Select the first nonzero column of a twisted diagonal matrix unit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks Matrix
variable {K G : Type} [Field K] [Group G] {c e r : ℕ}
    (T : Twisted K G c e) (i : Fin e) (g : G)

def live (u : Fin e) := ∃ k, T.twist g (Matrix.single i i 1) k u ≠ 0

open scoped _root_.Classical in
def support : Finset (Fin e) := Finset.univ.filter (live T i g)

theorem mem (u : Fin e) : u ∈ support T i g ↔ live T i g u := by
  simp [support]

theorem nonempty : (support T i g).Nonempty := by
  by_contra h
  have hz : T.twist g (Matrix.single i i 1) = 0 := by
    ext k u
    exact _root_.Classical.byContradiction fun hn => h ⟨u,(mem T i g u).mpr ⟨k,hn⟩⟩
  have hm := (T.twist g).map_eq_zero_iff.mp hz
  have he := congrArg (fun A : Arrays K e e => A i i) hm
  simp at he

def column := (support T i g).min' (nonempty T i g)

theorem hit : live T i g (column T i g) :=
  (mem T i g _).mp (Finset.min'_mem _ _)

theorem miss (j : Fin e) (hj : j.val < (column T i g).val) : ¬live T i g j :=
  fun hj' => not_le_of_gt (show j < column T i g from hj)
    (Finset.min'_le _ _ ((mem T i g j).mpr hj'))

end Adjust

end GI.LogSquared.FrameRAM
end
