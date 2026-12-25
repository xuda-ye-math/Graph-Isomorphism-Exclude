module

public import Isomorphism.LogSquared.FrameRAM.SelectList

@[expose] public section

/-! # Recognize a normalizer by comparing two generated subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace LocalSylow
variable {J : α → Type} [∀ i, Group (J i)] {n : α → ℕ}
    (u : ∀ i, J i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)


include faithful hn in
theorem normalizes (l : ∀ i, List (J i)) (hl : PermList Γ (fun i => (l i).map (u i))) :
    RowScan.Test u (fun i => normalizer (listGroup (l i))) Γ := by
  intro β Δ e h g hg
  obtain ⟨r,he⟩ := h
  have hd := hn.pull e r he
  have xs : PermList Δ (fun i => (l (e i)).map (u (e i))) := Word.pull hl e r he
  have ys : PermList Δ (fun i =>
      ((l (e i)).map (MulAut.conj (g i)).toMonoidHom).map (u (e i))) := by
    apply Word.congr (xs.conjugates hg hd)
    intro i
    simp only [List.map_map,Function.comp_def,MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply,map_mul,map_inv]
  apply (bit_and (ys.included xs hd) (xs.included ys hd)).congr
  intro i
  simp only [listGroup_map,map_le_map_iff_of_injective (faithful _),
    ← le_antisymm_iff,mem_normalizer_iff_map_conj_eq]
  rfl

end LocalSylow

end GI.LogSquared.FrameRAM
end
