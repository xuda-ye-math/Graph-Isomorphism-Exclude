module

public import Isomorphism.LogSquared.CoordinateRAM.Tick

@[expose] public section

/-! # Read an indexed subset member without generating all masks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native.Ranks
namespace DigitRead

variable {s : α → Cursor} {n t m : α → ℕ}

theorem advanceMany (h : Readable Γ s) (hm : Num Γ m) :
    Readable Γ (fun i => Cursor.advance^[m i] (s i)) := by
  let w := fun i k => encode (Cursor.advance^[k] (s i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  apply unpack
  refine Word.iterate (v := w) h.word hm ?_ h.word.length (fun i k _ => space (s i) k)
  have now : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  apply (tick (unpack (s := fun z => Cursor.advance^[z.2] (s z.1)) now)).congr
  intro z
  exact congrArg encode (Function.iterate_succ_apply' Cursor.advance z.2 (s z.1)).symm

open GI.Vector.Coordinates.Decompose.Effective.Binary (labels)
theorem member (hn : Num Γ n) (ht : Num Γ t)
    (i : ∀ b, Fin (labels (n b) (t b)).length) (hi : Num Γ (fun b => (i b).val))
    (j : ∀ b, Fin (n b)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (j b ∈ ((labels (n b) (t b)).get (i b)).val)) := by
  let v := fun b => Cursor.mk (n b) (t b) (i b).val
  have H : Readable Γ v := ⟨hn,ht,hi⟩
  exact (hit (advanceMany H hj)).congr fun b =>
    congrArg bit (propext (Cursor.label (n b) (t b) (i b) (j b)))

end DigitRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
