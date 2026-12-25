module

public import Isomorphism.LogSquared.ModelRAM.Action

@[expose] public section

/-! # Bounded iteration and multiplication for a trial companion column -/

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

theorem repeated {k : α → ℕ} (hp : Num Γ p) (ha : Num Γ a)
    (hc : Word Γ (fun i => Coeff.finVector (c i)))
    (hy : Word Γ (fun i => Coeff.finVector (y i))) (hk : Num Γ k) :
    Word Γ (fun i => Coeff.finVector ((PowerCode.step (c i))^[k i] (y i))) := by
  let v := fun i j => (PowerCode.step (c i))^[j] (y i)
  let w := fun i j => Coeff.finVector (v i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  let _ : ∀ z : α × ℕ, Fact (p z.1).Prime := fun z => inferInstanceAs (Fact (p z.1).Prime)
  have h := action (Γ := Δ) (p := fun z => p z.1) (a := fun z => a z.1)
    (c := fun z => c z.1) (x := fun z => v z.1 z.2)
    (hp.pull Prod.fst some fun _ _ => rfl) (ha.pull Prod.fst some fun _ _ => rfl)
    (hc.pull Prod.fst some fun _ _ => rfl) (Word.input Δ none)
  refine Word.iterate (v := w) hy hk ?_ ((ha.add (Num.const Γ 1)).add (ha.mul hp)) ?_
  · apply h.congr
    intro z
    simp only [w,v,Function.iterate_succ_apply']
  · intro i j _
    simpa only [w,Coeff.finVector,List.length_finRange] using Coeff.vector_length (List.finRange (a i)) (v i j)

theorem multiply (hp : Num Γ p) (ha : Num Γ a)
    (hc : Word Γ (fun i => Coeff.finVector (c i)))
    (hx : Word Γ (fun i => Coeff.finVector (x i)))
    (hy : Word Γ (fun i => Coeff.finVector (y i))) :
    Word Γ (fun i => Coeff.finVector (PowerCode.product (c i) (x i) (y i))) := by
  let _ : ∀ z : Σ i, Fin (a i), Fact (p z.1).Prime := fun z => inferInstanceAs (Fact (p z.1).Prime)
  have h := repeated (Γ := Γ.bindFin a) (p := fun z => p z.1) (a := fun z => a z.1)
    (c := fun z => c z.1) (y := fun z => y z.1)
    (hp.liftFin a) (ha.liftFin a) (hc.liftFin a) (hy.liftFin a) (Num.finIndex Γ a)
  apply (combine hp ha hx (fun i j => (PowerCode.step (c i))^[j.val] (y i)) h).congr
  intro i
  rw [PowerCode.product,storeVector_eq]

end GI.LogSquared.Wide.Wire.ModelPlay
end
