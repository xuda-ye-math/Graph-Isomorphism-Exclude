module

public import Isomorphism.LogSquared.ModelRAM.Vectors

@[expose] public section

/-! # Computing the columns of a companion matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)
open GI.LogSquared.Models.PowerCode (residues words words_length unitVector column step product storeVector_eq)

variable {p a : α → ℕ} {x y c : ∀ i, PowerCode.Word (p i) (a i)}
variable [∀ i, Fact (p i).Prime]

theorem unit (hp : Num Γ p) (ha : Num Γ a)
    (j : ∀ i, Fin (a i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Coeff.finVector (unitVector (p := p i) (j i))) := by
  apply vector_word ha
  apply (Coeff.iteEq (Num.finIndex Γ a) (hj.liftFin a)
    (Coeff.one (hp.liftFin a)) (Coeff.zero _ _)).congr
  intro z
  simp only [unitVector,Pi.single_apply,Fin.ext_iff]

theorem companion (hp : Num Γ p) (ha : Num Γ a)
    (hc : Word Γ (fun i => Coeff.finVector (c i)))
    (j : ∀ i, Fin (a i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Coeff.finVector (PowerCode.column (c i) (j i))) := by
  have h := Binary.le (Binary.ofNum (hj.add (Num.const Γ 2))) (Binary.ofNum ha)
  apply cases_word h
  · let e := @Subtype.val α (fun i => (j i).val + 2 ≤ a i)
    let _ : ∀ z, Fact ((p ∘ e) z).Prime := fun z => inferInstanceAs (Fact (p (e z)).Prime)
    apply (unit (hp.reindex e) (ha.reindex Subtype.val)
      (fun z => ⟨(j z.val).val+1,z.property⟩)
      ((hj.add (Num.const Γ 1)).reindex Subtype.val)).congr
    intro z
    simp only [Function.comp_apply,PowerCode.column,dite_eq_left (show (j z.val).val + 1 < a z.val from z.property)]
  · apply (hc.reindex Subtype.val).congr
    intro z
    simp only [Function.comp_apply,PowerCode.column,dite_eq_right (show ¬(j z.val).val + 1 < a z.val from z.property)]

end GI.LogSquared.Wide.Wire.ModelPlay
end
