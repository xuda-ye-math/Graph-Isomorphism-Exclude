module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Columns

@[expose] public section

/-!
# Coordinates of the ordered position and mark lists

The frame uses the rank in a deduplicated list. Here all entries are
already distinct. Consequently a unary column written in the original
order can be addressed by the exact indices used in restoration.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem axes_nodup : F.axisList.Nodup :=
  (List.nodup_finRange _).sigma fun _ => List.nodup_finRange _

theorem positions_nodup : (F.positionList b).Nodup := by
  unfold Frame.positionList
  apply List.Nodup.filterMap _ (axes_nodup F)
  intro a a' z ha ha'
  split at ha <;> simp only [Option.mem_def,Option.some.injEq,reduceCtorEq] at ha
  · split at ha' <;> simp only [Option.mem_def,Option.some.injEq,reduceCtorEq] at ha'
    · exact (congrArg Subtype.val ha).trans (congrArg Subtype.val ha').symm

theorem marks_nodup : (F.markList b).Nodup :=
  (positions_nodup F b).sigma fun _ => List.nodup_finRange _

theorem position_length : (F.positionList b).length = F.positionCount b := by
  rw [Frame.positionCount,List.dedup_eq_self.mpr (positions_nodup F b)]

theorem mark_length : (F.markList b).length = F.markCount b := by
  rw [Frame.markCount,List.dedup_eq_self.mpr (marks_nodup F b)]

theorem position_read (f : F.Active b → ℕ) (k : Fin (F.positionCount b)) :
    field (column (F.positionList b) f) k.val = f ((F.positionNumber b).symm k) := by
  obtain ⟨a,rfl⟩ := (F.positionNumber b).surjective k
  rw [Equiv.symm_apply_apply]
  exact read f (positions_nodup F b) (F.mem_positionList b) a

theorem mark_read (f : F.Mark b → ℕ) (k : Fin (F.markCount b)) :
    field (column (F.markList b) f) k.val = f ((F.markNumber b).symm k) := by
  obtain ⟨a,rfl⟩ := (F.markNumber b).surjective k
  rw [Equiv.symm_apply_apply]
  exact read f (marks_nodup F b) (F.mem_markList b) a

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
