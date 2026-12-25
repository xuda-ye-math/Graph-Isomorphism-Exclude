module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address

@[expose] public section

/-!
# Flattening the local alphabets

Each numbered position contributes a consecutive run of mark numbers.
The length, the parent position and the letter number can all be
computed from the alphabet sizes alone, including the empty case.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

noncomputable def letters (k : Fin (F.positionCount b)) :=
  (F.alphabet ((F.positionNumber b).symm k).val).points.length

theorem count_marks : F.markCount b = ∑ k, letters F b k := by
  rw [← mark_length F b,Frame.markList,position_order F b,List.sigma,List.length_flatMap,
    List.map_ofFn,Fin.sum_ofFn]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Function.comp_apply,List.length_map,List.length_finRange,letters]

theorem mark_column (f : F.Mark b → ℕ) :
    column (F.markList b) f =
      (List.finRange (F.positionCount b)).flatMap fun k =>
        (List.finRange (letters F b k)).flatMap fun i =>
          Codec.nat.put (f ⟨(F.positionNumber b).symm k,i⟩) := by
  rw [Frame.markList,position_order F b,sigma_column,List.ofFn_eq_map,List.flatMap_map]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

structure Sizes (Γ : Formula.Context α) (F : ∀ i, Frame (j i)) (b : Bool) : Prop where
  count : Num Γ (fun i => (F i).positionCount b)
  localSize : Num (Γ.bindFin fun i => (F i).positionCount b) (fun z => letters (F z.1) b z.2)

namespace Sizes

variable (h : Sizes Γ F b)
include h

theorem markCount : Num Γ (fun i => (F i).markCount b) :=
  (Num.sumFin h.count (f := fun i k => letters (F i) b k) h.localSize).congr
    (fun i => (count_marks (F i) b).symm)

theorem write (f : ∀ i, (F i).Mark b → ℕ)
    (hf : Num ((Γ.bindFin fun i => (F i).positionCount b).bindFin
      fun z => letters (F z.1) b z.2)
      (fun z => f z.1.1 ⟨((F z.1.1).positionNumber b).symm z.1.2,z.2⟩)) :
    Word Γ (fun i => column ((F i).markList b) (f i)) := by
  let table (i : α) (k : Fin ((F i).positionCount b)) (l : Fin (letters (F i) b k)) :=
    Codec.nat.put (f i ⟨((F i).positionNumber b).symm k,l⟩)
  have h' := tabulate h.localSize (fun z => table z.1 z.2) hf.put
  exact (tabulate h.count
    (fun i k => (List.finRange (letters (F i) b k)).flatMap (table i k)) h').congr
    (fun i => (mark_column (F i) b (f i)).symm)

variable (k : ∀ i, Fin ((F i).markCount b)) (hk : Num Γ (fun i => (k i).val))
include hk

theorem parent :
    Num Γ (fun i => ((F i).positionNumber b (((F i).markNumber b).symm (k i)).1).val) := by
  apply read_mark (F := F) (b := b) (f := fun i z => ((F i).positionNumber b z.1).val) _ k hk
  apply h.write
  simp only [Equiv.apply_symm_apply]
  exact (Num.finIndex Γ (fun i => (F i).positionCount b)).liftFin
    (fun z => letters (F z.1) b z.2)

theorem letter : Num Γ (fun i => (((F i).markNumber b).symm (k i)).2.val) := by
  apply read_mark (F := F) (b := b) (f := fun _ z => z.2.val) _ k hk
  apply h.write
  exact Num.finIndex _ _

end Sizes

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
