module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameTransport
public import GIReduce.LogSquared.Coordinates.FrameTransfer

@[expose] public section

/-! # Read a local coefficient with the exact source to target scalar ratio -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open scoped _root_.Classical
variable {p k n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    {d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (c : ∀ i, Basis (Fin (m i)) (K i) (W i))
    (e : ∀ i, V i ≃ₗ[K i] W i)


variable {l t : α → ℕ} {U X : α → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module (K i) (X i)]
    (a : ∀ i, Basis (Fin (l i)) (K i) (U i))
    (w : ∀ i, Basis (Fin (t i)) (K i) (X i))
    (f : ∀ i, U i ≃ₗ[K i] X i) (g : ∀ i, W i ≃ₗ[K i] X i)


theorem scaledEntry (h : Nonunit.Visible Γ d) (hm : Num Γ m) (ht : Num Γ t)
    (he : Conjugation b c e Γ d) (hf : Conjugation a w f Γ d)
    (hg : Entries c w g Γ d) (r : ∀ i, Fin (l i)) (hr : Num Γ (fun i => (r i).val))
    (s : ∀ i, Fin (n i)) (hs : Num Γ (fun i => (s i).val)) :
    TensorPlay.Scalar Γ d (fun i =>
      ((firstWeight (b i) (c i) (e i) / firstWeight (a i) (w i) (f i) : (K i)ˣ) : K i) *
        (a i).repr ((f i).symm (g i (e i (b i (s i))))) (r i)) := by
  let j := fun i => (⟨0,Nat.zero_lt_of_lt (s i).isLt⟩ : Fin (n i))
  let k := fun i => (⟨0,Nat.zero_lt_of_lt (r i).isLt⟩ : Fin (l i))
  have inc : Inclusion Γ Γ (fun i => i) := ⟨id,fun _ _ => rfl⟩
  apply Word.congr (transport b c e a w f g h hm ht he hf hg j (Num.const Γ 0)
    k (Num.const Γ 0) inc r hr s hs)
  intro i
  apply congrArg (row (Coordinates.fromBasis (d i)).tests)
  dsimp only [j,k]
  rw [first_transfer,map_smul,Finsupp.smul_apply,smul_eq_mul]

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
