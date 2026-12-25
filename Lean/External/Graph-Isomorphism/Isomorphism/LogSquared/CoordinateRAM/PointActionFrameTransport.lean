module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameCompose

@[expose] public section

/-! # Carry a readable local action between independently normalized frames -/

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

theorem transport (h : Nonunit.Visible Γ d) (hm : Num Γ m) (ht : Num Γ t)
    (he : Conjugation b c e Γ d) (hf : Conjugation a w f Γ d)
    (hg : Entries c w g Γ d) (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, Fin (l i)) (hk : Num Γ (fun i => (k i).val)) :
    Entries b a (fun i =>
      ((normalized (b i) (c i) (e i) (j i)).trans (g i)).trans
        (normalized (a i) (w i) (f i) (k i)).symm) Γ d := by
  obtain ⟨left,_⟩ := tables b c e h hm he j hj
  obtain ⟨_,right⟩ := tables a w f h ht hf k hk
  let u := fun i => normalized (b i) (c i) (e i) (j i)
  let v := fun i => normalized (a i) (w i) (f i) (k i)
  intro β Δ z inc
  exact compose b w (fun i => (u i).trans (g i)) a (fun i => (v i).symm)
    h ht (compose b c u w g h hm left hg) right inc

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
