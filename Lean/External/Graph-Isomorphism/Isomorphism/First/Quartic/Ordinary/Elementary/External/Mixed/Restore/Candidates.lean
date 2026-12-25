module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Request
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Enumerate

@[expose] public section

/-!
# Exact sublist order for the small-support kernel

The bounded subset scan uses the first slot as the most significant
bit. The kernel uses `List.sublists`, which uses that slot as the least
significant bit. Reverse the slot order for the scan, then reverse each
mask to read it in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

open GI.Tables GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

private theorem all_subsets {X : Type} [DecidableEq X] (xs : List X) (m : ℕ)
    (hm : xs.length ≤ m) :
    xs.sublists'.map List.toFinset = Subset.choices xs m := by
  induction xs generalizing m with
  | nil => simp [Subset.choices]
  | cons a xs ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have h := Nat.le_of_succ_le_succ hm
      rw [List.sublists'_cons,List.map_append,ih (m+1) (Nat.le_succ_of_le h),Subset.choices,
        ← ih m h,List.map_map,List.map_map]
      simp [Function.comp_def]

theorem candidates_eq {X : Type} [DecidableEq X] (xs : List X) (hn : xs.Nodup) (k : ℕ) :
    candidates xs k = Subset.choices xs.reverse k := by
  rw [← filter_choices _ (List.nodup_reverse.mpr hn) _ k le_rfl,← all_subsets _ _ le_rfl,
    List.sublists'_reverse,List.map_map]
  simp [candidates,Function.comp_def]

abbrev reversed (A : Board) : Board where
  X := A.X
  d := ⟨A.d.points.reverse,List.nodup_reverse.mpr A.d.distinct,fun x => List.mem_reverse.mpr (A.d.full x)⟩

private theorem displayed (A : Board) (I : Finset A.X) :
    A.code I = A.d.points.map (fun x => decide (x ∈ I)) := by
  rw [← Ordered.listing,List.map_map,Board.code,QuarticProjection.Listed.mask,List.ofFn_eq_map]
  simp [Function.comp_def,A.member,Board.slot]

theorem reverse_mask (A : Board) (I : Finset A.X) :
    ((reversed A).code I).reverse = A.code I := by
  rw [displayed,displayed]
  simp [reversed]

variable {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data Γ t)
include h

theorem candidates :
    Roster Γ (fun i => board (t i).x.a)
      (fun i => Batches.candidates (t i).xs (t i).x.B.t) := by
  let A := fun i => board (t i).x.a
  let l := fun i => Batches.candidates (t i).xs (t i).x.B.t
  have d := h.visible.display
  have c := Cover.choices (A := fun i => reversed (A i)) d.count d.power d.parameter
  have cc : Roster Γ (fun i => reversed (A i)) l :=
    Archive.Visible.congr c fun i => (candidates_eq (t i).xs (A i).d.distinct _).symm
  apply Archive.visible (X := fun i => Finset (A i).X) (f := fun i => (A i).code) (l := l)
    (Archive.Visible.count cc)
  exact (Archive.Visible.entries cc).reverse.congr fun z => reverse_mask (A z.1) _

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

