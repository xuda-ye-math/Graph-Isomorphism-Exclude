module

public import Isomorphism.LogSquared.LocalRAM.OrderedFilter

@[expose] public section

/-! # The original mark number at each retained index -/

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

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

abbrev original (k : Fin (Marks.count F b)) :=
  F.markNumber b (((Marks.index F b).symm k).val)

def kept (k : Fin (F.markCount b)) := Marks.Keep F b ((F.markNumber b).symm k)

instance (k : Fin (F.markCount b)) : Decidable (kept F b k) := by
  unfold kept
  infer_instance

theorem nodup : (Marks.elements F b).Nodup :=
  restrict_nodup (Marks.Keep F b) (marks_nodup F b)

theorem count : Marks.count F b = ∑ k, bit (kept F b k) := by
  rw [Marks.count,List.dedup_eq_self.mpr (nodup F b)]
  change (restrictList (Marks.Keep F b) (F.markList b)).length = _
  rw [restrict_length,mark_order F b,List.map_ofFn,Fin.sum_ofFn]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Function.comp_apply,kept]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

def addresses := column (Marks.elements F b) (fun p => (F.markNumber b p.val).val)

theorem addresses_eq :
    addresses F b = (List.finRange (F.markCount b)).flatMap
      (fun k => if kept F b k then Codec.nat.put k.val else []) := by
  unfold addresses RowMarks.column fields
  rw [List.flatMap_map]
  refine (restrict_flat (Marks.Keep F b) (F.markList b)
    (fun p => Codec.nat.put (F.markNumber b p).val)).trans ?_
  rw [mark_order F b,List.ofFn_eq_map,List.flatMap_map]
  simp only [Equiv.apply_symm_apply,kept]

theorem read_original (k : Fin (Marks.count F b)) :
    field (addresses F b) k.val = (original F b k).val := by
  obtain ⟨a,rfl⟩ := (Marks.index F b).surjective k
  rw [original,Equiv.symm_apply_apply]
  exact RowMarks.read (fun p : Marks.Point F b => (F.markNumber b p.val).val)
    (nodup F b) (Marks.mem F b) a

theorem injective : Function.Injective (original F b) :=
  (F.markNumber b).injective.comp (Subtype.val_injective.comp (Marks.index F b).symm.injective)

end Thin

end Bilateral
end GI.LogSquared.Wide.Wire
end
