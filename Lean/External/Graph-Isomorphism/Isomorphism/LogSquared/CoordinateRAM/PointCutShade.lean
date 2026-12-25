module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutKey

@[expose] public section

/-! # Recover any membership digit of a selected letter from its positive tag -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


open GI.RAM.Quartic

namespace Input
variable (u : Input)

theorem positive_tag (x : u.Row) (h : u.tag x ≠ 0) :
    ∃ hc : compress u.C (u.origin x), ∃ t : Native.letters u.C (u.origin x) hc,
      u.tag x = t.val+1 ∧ ∀ j, (u.shade x j = true ↔ t ∈ u.R.sets (u.origin x) hc j) := by
  cases x with
  | inl => exact (h rfl).elim
  | inr a =>
    refine ⟨u.R.compressed a.1.1,a.2.val,rfl,fun j => ?_⟩
    change a.1.2.val.val j = true ↔ a.2.val ∈ u.R.labels a.1.1 j
    exact (iff_of_eq (congrArg (fun b => b = true) (congrFun a.2.property j).symm)).trans
      decide_eq_true_iff

end Input

open GI.RAM.First.Quartic.LabelScheme
namespace Site
variable {z : α → Input} {x y : ∀ i, (z i).Row}

theorem sameSlot (h : Site Γ z x) (t : Site Γ z y) :
    Num Γ (fun i => bit ((z i).origin (x i) = (z i).origin (y i))) := by
  obtain ⟨j,hj,ej⟩ := h.slot
  obtain ⟨k,hk,ek⟩ := t.slot
  apply (bit_eq_num hj hk).congr
  intro i
  apply congrArg bit
  exact (propext (Fin.val_inj.trans
    ((z i).C.activeRows_spec.nodup.get_inj_iff (i := j i) (j := k i)).symm)).trans
      (congrArg₂ Eq (ej i) (ek i))

end Site

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
