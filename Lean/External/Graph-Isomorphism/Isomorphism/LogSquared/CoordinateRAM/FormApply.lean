module

public import Isomorphism.LogSquared.CoordinateRAM.TensorRead

@[expose] public section

/-! # Contract a readable form against one column of a represented action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

theorem contraction {F W : Type} [Field F] [AddCommGroup W] [Module F W] {t : ℕ}
    (r : Basis (Fin t) F W) (e : W ≃ₗ[F] W) (f : Dual F W) (j : Fin t) :
    (∑ i, entry r e i j * f (r i)) = f (e (r j)) := by
  have h := congrArg f (r.sum_repr (e (r j)))
  simpa only [map_sum,map_smul,smul_eq_mul,GI.LogSquared.Coordinates.Native.TensorIndex.entry] using h

theorem applyColumn (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (h : Read (Γ.bindFin n) (fun z => c z.1) (fun z => b z.1) (fun z => a z.1))
    (f : ∀ i, Dual (K i) (V i))
    (hf : Word (Γ.bindFin n) (fun z => row (Coordinates.fromBasis (c z.1)).tests
      (f z.1 (b z.1 z.2))))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (c i)).tests (f i (a i (b i (j i))))) := by
  have u := h Sigma.snd (fun z => j z.1) (Num.finIndex Γ n) (hj.liftFin n)
  have v := (hc.liftFin n).mul _ _ u hf
  apply (Factor.field_sum hc hn (fun i k => entry (b i) (a i) k (j i) * f i (b i k)) v).congr
  intro i
  rw [contraction]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
