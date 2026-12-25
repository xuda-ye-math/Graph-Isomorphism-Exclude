module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Signed
public import Isomorphism.SingleExponential.Auxiliary.Components.Read
public import GIMachine.Auxiliary.SingleExponential.Rectangle.Job

@[expose] public section

/-!
# Reading the rectangular and one-sided spaces in ambient coordinates

All five families use the same multiplication table. The reversed
basis on the left has unchanged coordinates in the ambient ring.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

abbrev Entry.unreverse (e : Entry) : e.R.coeffᵐᵒᵖ →ₗ[e.F] e.W :=
  e.R.coeff.val.toLinearMap.comp (opLinearEquiv e.F).symm.toLinearMap

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry}
    (h : Read Γ e)
include h

theorem ambient : Shown Γ (fun i => (e i).ambient.2) := ⟨h.prime,h.width⟩

theorem inside :
    Map Γ (fun i => (e i).vBasis.2) (fun i => (e i).ambient.2) (fun i => (e i).V.subtype) :=
  Map.of_rows ⟨h.prime,h.dimension⟩ h.ambient h.space

theorem insideU :
    Map Γ (fun i => (e i).uBasis.2) (fun i => (e i).ambient.2) (fun i => (e i).U.subtype) :=
  Map.of_rows ⟨h.prime,h.right_size⟩ h.ambient h.right

theorem insideL :
    Map Γ (fun i => (e i).lBasis.2) (fun i => (e i).ambient.2) (fun i => (e i).L.subtype) :=
  Map.of_rows ⟨h.prime,h.left_size⟩ h.ambient h.left

theorem insideA :
    Map Γ (fun i => (e i).aBasis.2) (fun i => (e i).ambient.2)
      (fun i => (e i).P.coeff.val.toLinearMap) :=
  Map.of_rows ⟨h.prime,h.first_size⟩ h.ambient h.first

theorem insideB :
    Map Γ (fun i => (e i).reversed) (fun i => (e i).ambient.2) (fun i => (e i).unreverse) :=
  Map.of_rows ⟨h.prime,h.second_size⟩ h.ambient h.second

theorem p_value (j : ∀ i, Fin (e i).listed.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (e i).vector ((e i).P.lift ((e i).listed.get (j i))).val) := by
  let k := fun i => Fin.cast (List.length_map (f := fun g => ((e i).P.lift g).val)
    (as := (e i).listed)).symm (j i)
  apply (h.ambient.get (l := fun i => (e i).pRows) h.pLifts k hj).congr
  intro i
  unfold Entry.pRows
  erw [List.get_eq_getElem,List.getElem_map]
  rfl

theorem r_inverse (j : ∀ i, Fin (e i).listed.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (e i).vector (((e i).R.lift ((e i).listed.get (j i)))⁻¹).val) := by
  apply BasisRAM.inverse h.algebra (fun i => (e i).R.lift ((e i).listed.get (j i)))
  let k := fun i => Fin.cast (List.length_map (f := fun g => ((e i).R.lift g).val)
    (as := (e i).listed)).symm (j i)
  apply (h.ambient.get (l := fun i => (e i).rRows) h.rLifts k hj).congr
  intro i
  unfold Entry.rRows
  erw [List.get_eq_getElem,List.getElem_map]
  rfl

end Read

end GI.RAM.Auxiliary.SingleExponential.Components
