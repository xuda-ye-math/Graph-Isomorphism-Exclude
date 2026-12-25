module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address

@[expose] public section

/-!
# Reading the two components of an active axis

The axes are filtered in slot-major order. Both columns use exactly
the same filter and therefore use the frame's own position numbers.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem position_column (f : F.Axis → ℕ) :
    column (F.positionList b) (fun a => f a.val) =
      (List.finRange F.m).flatMap fun i =>
        (List.finRange (F.factors i).maps.length).flatMap fun t =>
          if F.axisLate ⟨i,t⟩ = b then Codec.nat.put (f ⟨i,t⟩) else [] := by
  rw [Frame.positionList,filter_column,Frame.axisList,List.sigma,List.flatMap_assoc]
  simp only [List.flatMap_map]

end

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

structure Axes (Γ : Formula.Context α) (F : ∀ i, Frame (j i)) (b : Bool) : Prop where
  slots : Num Γ (fun i => (F i).m)
  factors : Num (Γ.bindFin fun i => (F i).m) (fun z => ((F z.1).factors z.2).maps.length)
  flag : Num ((Γ.bindFin fun i => (F i).m).bindFin fun z => ((F z.1).factors z.2).maps.length)
    (fun z => bit ((F z.1.1).axisLate ⟨z.1.2,z.2⟩ = b))

namespace Axes

variable (h : Axes Γ F b)
include h

theorem write (f : ∀ i, (F i).Axis → ℕ)
    (hf : Num ((Γ.bindFin fun i => (F i).m).bindFin fun z => ((F z.1).factors z.2).maps.length)
      (fun z => f z.1.1 ⟨z.1.2,z.2⟩)) :
    Word Γ (fun i => column ((F i).positionList b) (fun a => f i a.val)) := by
  let entry (i : α) (k : Fin (F i).m) (t : ((F i).factors k).Index) :=
    if (F i).axisLate ⟨k,t⟩ = b then Codec.nat.put (f i ⟨k,t⟩) else []
  have e := tabulate h.factors (fun z => entry z.1 z.2) (filtered h.flag hf)
  exact (tabulate h.slots
    (fun i k => (List.finRange ((F i).factors k).maps.length).flatMap (entry i k)) e).congr
    (fun i => (position_column (F i) b (f i)).symm)

variable (k : ∀ i, Fin ((F i).positionCount b)) (hk : Num Γ (fun i => (k i).val))
include hk

theorem slot : Num Γ (fun i => (((F i).positionNumber b).symm (k i)).val.1.val) := by
  exact read_position (F := F) (b := b) (f := fun _ x => x.val.1.val)
    (h.write (fun _ x => x.1.val) ((Num.finIndex Γ (fun i => (F i).m)).liftFin
      (fun z => ((F z.1).factors z.2).maps.length))) k hk

theorem part : Num Γ (fun i => (((F i).positionNumber b).symm (k i)).val.2.val) := by
  exact read_position (F := F) (b := b) (f := fun _ x => x.val.2.val)
    (h.write (fun _ x => x.2.val) (Num.finIndex _ _)) k hk

end Axes
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
