module

public import Isomorphism.LogSquared.CoordinateRAM.Flagged
public import GIReduce.LogSquared.Coordinates.OrbitMatch

@[expose] public section

/-! # Read the extra label beyond the four subset columns and spectral slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine

def extraAt (z : ChiefJob) (k : Fin z.D.activeRows.length) : Fin (axes z).length :=
  ⟨(z.D.axes.map (Sum.inl (β := z.D.activeSlots))).length + k.val,by
    rw [axes,Physical.axes,List.length_append,List.length_map,List.length_map]
    exact Nat.add_lt_add_left k.isLt _⟩

theorem extraAt_eq (z : ChiefJob) (k : Fin z.D.activeRows.length) :
    (axes z).get (extraAt z k) = .inr (z.D.activeRows.get k) := by
  simp only [axes,Physical.axes,extraAt,List.get_eq_getElem]
  rw [List.getElem_append_right (Nat.le_add_right _ _),List.getElem_map]
  simp

include h in
theorem extraDigit (w : Widths Γ y) (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a) :
    Num Γ (fun i => (Physical.lineIndex (y i).D (y i).covers (y i).main (r i) (a i)).val) := by
  obtain ⟨k,hk,e⟩ := ha
  have hv : Num Γ (fun i => (extraAt (y i) (k i)).val) := by
    apply ((((layers h).activeLength.mul (Num.const Γ 4)).add (layers h).lineLength).add hk).congr
    intro i
    simp only [extraAt,GI.Vector.Affine.Frame.Chief.axes,Digit.axes,
      List.length_map,List.length_append,List.length_product,List.length_finRange]
  apply (digit h w r _ hr hv).congr
  intro i
  rw [extraAt_eq,e]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
