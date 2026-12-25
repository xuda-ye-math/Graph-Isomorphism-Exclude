module

public import GIReduce.LogSquared.Coordinates.TensorIndex
public import GIMachine.Quartic.Affine.Factor.Operations
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-! # Accessible entries of a Kronecker square -/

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

theorem halves (hn : Num Γ n) (j : ∀ i, Fin (n i * n i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (finProdFinEquiv.symm (j i)).1.val) ∧
      Num Γ (fun i => (finProdFinEquiv.symm (j i)).2.val) := by
  have d := First.Atom.Prime.divide hj hn
  exact ⟨d,(hj.sub (hn.mul d)).congr fun _ => Nat.mod_eq_sub_mul_div.symm⟩

def Read (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (a : ∀ i, V i ≃ₗ[K i] V i) :=
  ∀ r s : ∀ i, Fin (n i), Num Γ (fun i => (r i).val) → Num Γ (fun i => (s i).val) →
    Word Γ (fun i => row (Coordinates.fromBasis (c i)).tests (entry (b i) (a i) (r i) (s i)))

theorem tensor (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (h : Read Γ c b a) :
    Read Γ c (fun i => square (b i)) (fun i => TensorProduct.congr (a i) (a i)) := by
  intro r s hr hs
  obtain ⟨rr,rt⟩ := halves hn r hr
  obtain ⟨sr,st⟩ := halves hn s hs
  have f := h _ _ rr sr
  have g := h _ _ rt st
  exact (hc.mul _ _ f g).congr fun i => congrArg (row (Coordinates.fromBasis (c i)).tests)
    (squareEntry _ _ _ _).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
