module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkTest

@[expose] public section

/-! # Evaluate the recovered letter using one forward action on marked sites -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape
namespace Positions
variable {z : α → Input} (h : Positions Γ z)
    (j : ∀ i, (z i).R.Big)
    (hj : Spectral.At Γ (fun i => (z i).slots) (fun i => (j i).val))
    (x : ∀ i, (z i).Letter (j i)) (hx : Num Γ (fun i => (x i).val))
include h hj hx

theorem letterValue (out : ∀ i, (z i).Letter (j i))
    (fixed : ∀ i, (z i).R.letterAt (j i) (x i) = none → out i = x i)
    (forward : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ m : ∀ i, (z (e i)).R.Marked,
      (∀ i, (z (e i)).R.letterAt (j (e i)) (x (e i)) = some (m i)) →
      Spectral.At Δ (fun i => (z (e i)).sites) (fun i => Sum.inr (m i)) →
      Num Δ (fun i => (out (e i)).val)) :
    Num Γ (fun i => (out i).val) := by
  let P := fun i => (z i).R.letterAt (j i) (x i) = none
  apply cases_word (P := P) (h.absent j hj x hx)
  · exact Word.congr (hx.reindex (@Subtype.val α P)) fun i =>
      congrArg (fun a => ones a.val) (fixed i.val i.property).symm
  let f := @Subtype.val α (fun i => ¬ P i)
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  choose m hm using fun i : Subtype (fun i => ¬ P i) =>
    Option.ne_none_iff_exists'.mp i.property
  apply forward inc m hm
  exact (h.pull inc).markedAt (fun i => j (f i)) (hj.weaken inc) (fun i => x (f i))
    (hx.reindex f) m hm

end Positions

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
