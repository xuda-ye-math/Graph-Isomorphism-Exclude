module

public import Isomorphism.LogSquared.ModelRAM.Columns

@[expose] public section

/-! # Multiplication by the companion transformation -/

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

theorem combine (hp : Num Γ p) (ha : Num Γ a)
    (hx : Word Γ (fun i => Coeff.finVector (x i)))
    (v : ∀ i, Fin (a i) → PowerCode.Word (p i) (a i))
    (hv : Word (Γ.bindFin a) (fun z => Coeff.finVector (v z.1 z.2))) :
    Word Γ (fun i => Coeff.finVector (∑ j, x i j • v i j)) := by
  let b := fun i => Matrix.of (v i)
  have mat := Affine.Radical.matrix_rows (M := b) ha hv
  apply (Coeff.matrix_vecMul hp ha hx mat).congr
  intro i
  apply congrArg Coeff.finVector
  funext j
  simp only [Matrix.vecMul,dotProduct,b,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem action (hp : Num Γ p) (ha : Num Γ a)
    (hc : Word Γ (fun i => Coeff.finVector (c i)))
    (hx : Word Γ (fun i => Coeff.finVector (x i))) :
    Word Γ (fun i => Coeff.finVector (PowerCode.step (c i) (x i))) := by
  let _ : ∀ z : Σ i, Fin (a i), Fact (p z.1).Prime := fun z => inferInstanceAs (Fact (p z.1).Prime)
  have h := companion (Γ := Γ.bindFin a) (p := fun z => p z.1) (a := fun z => a z.1)
    (c := fun z => c z.1) (hp.liftFin a) (ha.liftFin a) (hc.liftFin a)
    (fun z => z.2) (Num.finIndex Γ a)
  apply (combine hp ha hx (fun i => PowerCode.column (c i)) h).congr
  intro i
  rw [PowerCode.step,storeVector_eq]

end GI.LogSquared.Wide.Wire.ModelPlay
end
