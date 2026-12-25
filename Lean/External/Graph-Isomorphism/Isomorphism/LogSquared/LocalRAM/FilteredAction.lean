module

public import Isomorphism.LogSquared.LocalRAM.AddressMap

@[expose] public section

/-!
# Restricting a numbered permutation to the retained marks

The original action preserves the filter. A lookup in the full
table and one reverse lookup in the directory suffice at each mark.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Thin

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

theorem image {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
    (g : j.cover.group) (k : Fin (Marks.count F b)) :
    F.numberedMarks b g (original F b k) = original F b (Marks.action F b g k) := by
  obtain ⟨p,rfl⟩ := (Marks.index F b).surjective k
  rw [Marks.apply_index,original,original,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    F.numberedMarks_apply]
  rfl

theorem Directory.action (h : Directory Γ F b) (g : ∀ i, (j i).cover.group)
    (hg : Scan.Table Γ (fun i => (F i).numberedMarks b (g i))) :
    Scan.Table Γ (fun i => Marks.action (F i) b (g i)) := by
  let n := fun i => Marks.count (F i) b
  have all : Directory (Γ.bindFin n) (fun z => F z.1) b :=
    ⟨h.length.liftFin n,h.entries.liftFin n⟩
  apply Scan.table h.length
  apply all.back
  have hk := all.full Sigma.snd (Num.finIndex Γ n)
  apply ((hg.liftFin n).apply (j := fun z => original (F z.1) b z.2) hk).congr
  exact fun z => congrArg Fin.val (image (F z.1) b (g z.1) z.2)

theorem projected {d : ℕ} {j : Internal d} {F : Frame j} (b : Bool)
    (s : F.RowSource) (g : s.D) :
    Marks.action F b g.val = (Marks.projection b s).points g := by
  ext k
  obtain ⟨p,rfl⟩ := (Marks.index F b).surjective k
  rw [Marks.apply_index,Marks.point_apply]

end Thin

end Bilateral
end GI.LogSquared.Wide.Wire
end
