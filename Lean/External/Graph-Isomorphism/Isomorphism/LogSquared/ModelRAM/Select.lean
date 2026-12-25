module

public import Isomorphism.LogSquared.ModelRAM.Find
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Distinct

@[expose] public section

/-! # Computing the first valid companion and the ordered field table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

theorem Supply.chosen (s : Supply Γ u) :
    Value Γ u (fun i => PowerCode.choose (u i).p (u i).a) :=
  first_value s.rows (fun _ => PowerCode.testField) (fun _ => 0) s.zero
    (field_test s.here s.next)

theorem Supply.selected (s : Supply Γ u) :
    Value Γ u (fun i => (PowerCode.selected (u i).p (u i).a).get) := by
  apply Word.congr s.chosen
  intro i
  apply congrArg Coeff.finVector
  funext j
  simp [PowerCode.selected,Vector.get]
  rfl

theorem Supply.elements (s : Supply Γ u) :
    Archive.Visible Γ (fun _ => Coeff.finVector)
      (fun i => (PowerCode.elements (u i).p (u i).a).rows) := by
  apply s.rows.dedup
  exact s.here.up.eq s.next.here s.next.next

theorem Value.reciprocal (hx : Value Γ u x) (hc : Value Γ u c) (s : Supply Γ u) :
    Value Γ u (fun i => PowerCode.reciprocal (c i) (x i)) := by
  let q := fun i y => decide (PowerCode.product (c i) (x i) y = PowerCode.unitVector 0)
  have h := (hx.up.mul s.here hc.up s.next).eq s.next.one s.next
  have r := first_value s.rows q (fun _ => 0) s.zero
    (h.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)
  apply (Word.iteEq (hx.eq s.zero s) (Num.const Γ 1) s.zero r).congr
  intro i
  simp only [bit_eq,PowerCode.reciprocal,q]
  split <;> rfl

end GI.LogSquared.Wide.Wire.ModelPlay
end
