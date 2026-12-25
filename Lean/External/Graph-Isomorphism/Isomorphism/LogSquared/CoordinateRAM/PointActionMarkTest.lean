module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkSearch
public import Isomorphism.LogSquared.CoordinateRAM.PointBlocks

@[expose] public section

/-! # Test for an unmarked letter and locate each marked one -/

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

theorem matchBits :
    Num (Γ.bindFin fun i => (z i).sites.length) (fun t => bit
      ((z t.1).matchesLetter (j t.1) (x t.1) ((z t.1).sites.get t.2) = true)) := by
  let n := fun i => (z i).sites.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.pull inc).get Sigma.snd (Num.finIndex Γ n)
  have a := GI.RAM.First.Quartic.OrbitScan.same (fun i => (z i.1).C.activeRows_spec) t.slot (hj.liftFin n)
  have b := bit_eq_num t.tag ((hx.liftFin n).add (Num.const _ 1))
  apply (bit_and a b).congr
  intro i
  simp only [Input.matchesLetter,decide_eq_true_eq]

theorem absent :
    Num Γ (fun i => bit ((z i).R.letterAt (j i) (x i) = none)) := by
  apply (find_none (l := fun i => (z i).sites)
    (q := fun i => (z i).matchesLetter (j i) (x i)) h.count (h.matchBits j hj x hx)).congr
  intro i
  simp only [Input.markSearch,Option.map_eq_none_iff]

theorem markedAt (m : ∀ i, (z i).R.Marked)
    (hm : ∀ i, (z i).R.letterAt (j i) (x i) = some (m i)) :
    Spectral.At Γ (fun i => (z i).sites) (fun i => Sum.inr (m i)) := by
  refine find_some (l := fun i => (z i).sites)
    (q := fun i => (z i).matchesLetter (j i) (x i)) h.count (h.matchBits j hj x hx) ?_
  intro i
  rw [Input.markSearch,hm i]
  rfl

end Positions

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
