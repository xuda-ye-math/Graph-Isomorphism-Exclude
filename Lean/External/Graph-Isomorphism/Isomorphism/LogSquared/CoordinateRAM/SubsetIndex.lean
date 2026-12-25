module

public import Isomorphism.LogSquared.CoordinateRAM.SubsetRead
public import Isomorphism.LogSquared.CoordinateRAM.SubsetVisible
public import GIReduce.LogSquared.Coordinates.SubsetAt

@[expose] public section

/-! # Read an actual subset digit and test membership in the prescribed order -/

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
variable (w : Widths Γ y) (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hl : ∀ i, compress (y i).D (a i))

include h w hr ha

theorem subsetDigit (k : α → Fin 4) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((positions (y i)).get (r i) (.inl (.inl (a i,k i)))).val) := by
  obtain ⟨j,hj,e⟩ := ChiefScan.Layers.Axes.active (ys := fun i => (y i).D.lineSlots)
    (k := k) ha hk
  let f : ∀ i, Fin (axes (y i)).length := fun i => ⟨(j i).val,by
    rw [axes,Physical.axes,List.length_append,List.length_map]
    exact lt_of_lt_of_le (j i).isLt (Nat.le_add_right _ _)⟩
  have he (i) : (axes (y i)).get (f i) = .inl (.inl (a i,k i)) := by
    have eq := e i
    rw [List.get_eq_getElem] at eq
    simp only [axes,Physical.axes,List.get_eq_getElem,f]
    rw [List.getElem_append_left (by rw [List.length_map]; exact (j i).isLt),
      List.getElem_map,eq]
  exact (digit h w r f hr hj).congr fun i =>
    congrArg (fun x => ((positions (y i)).get (r i) x).val) (he i)

theorem retainedAt (k : α → Fin 4) (hk : Num Γ (fun i => (k i).val))
    (v : ∀ i, Fin (Physical.count (y i).D (a i) (hl i))) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i ∈ Physical.retained (y i).D (y i).covers (y i).main
      (r i) (a i) (hl i) (k i))) := by
  choose j hj eq using fun i => Physical.subsetAt (y i).D (y i).covers (y i).main
    (a i) (hl i) (r i) (k i)
  have n := letterCount (layers h) a ha h.degree hl
  have t := firstWidth (layers h) a ha h.degree hl
  have u := (subsetDigit h w r hr a ha k hk).congr (n := fun i => (j i).val) (fun i => (hj i).symm)
  apply (DigitRead.member n t j u v hv).congr
  intro i
  rw [eq i]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
