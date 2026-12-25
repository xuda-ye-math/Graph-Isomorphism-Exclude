module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionUpdateDigit
public import GIReduce.LogSquared.Coordinates.FrameContract

@[expose] public section

/-! # Read both directions of a tensor operator in the original row basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

open GI.Vector.Coordinates.Decompose

variable (T : ∀ i, (⨂[K i] x, W i x) ≃ₗ[K i] (⨂[K i] x, W i x))
open GI.LogSquared.Coordinates.FrameScale

structure Bidirectional (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop where
  visible : Nonunit.Visible Γ b
  size : Num Γ m
  length : Num Γ (fun i => (l i).length)
  widths : Radix.Entries (Γ := Γ) w l
  pairs : Pairs B d hl Γ b
  forward : Coefficients d Γ b (fun i => (T i).toLinearMap)
  backward : Coefficients d Γ b (fun i => (T i).symm.toLinearMap)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem restrictBoth (a : Bidirectional B d hl T Γ b)
    {β : Type} {Δ : Formula.Context β} {u : β → α} (inc : Inclusion Γ Δ u) :
    Bidirectional (fun i => B (u i)) (fun i => d (u i)) (fun i => hl (u i)) (fun i => T (u i))
      Δ (fun i => b (u i)) := by
  refine ⟨a.visible.weaken inc, a.size.weaken inc, a.length.weaken inc, ?_, ?_, ?_, ?_⟩
  · intro γ Θ v j
    exact a.widths (u ∘ v) ⟨j.port ∘ inc.port,fun i z =>
      (j.value (inc.port i) z).trans (inc.value i (v z))⟩
  · intro γ Θ v j
    exact a.pairs (u := u ∘ v) ⟨j.port ∘ inc.port,fun i z =>
      (j.value (inc.port i) z).trans (inc.value i (v z))⟩
  · intro γ Θ v j
    exact a.forward (u := u ∘ v) ⟨j.port ∘ inc.port,fun i z =>
      (j.value (inc.port i) z).trans (inc.value i (v z))⟩
  · intro γ Θ v j
    exact a.backward (u := u ∘ v) ⟨j.port ∘ inc.port,fun i z =>
      (j.value (inc.port i) z).trans (inc.value i (v z))⟩

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
