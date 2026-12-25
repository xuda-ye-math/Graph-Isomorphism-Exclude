module

public import Isomorphism.LogSquared.CoordinateRAM.PolarProject

@[expose] public section

/-! # Compose actual invertible covector maps in both directions -/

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

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open scoped commutatorElement

structure Reversible (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (A : ∀ i, Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i)) : Prop where
  forward : Operates Γ c b (fun i => A i)
  backward : Operates Γ c b (fun i => ⇑((A i)⁻¹))

variable {A B : ∀ i, Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i)}

theorem Reversible.inv (w : Reversible Γ c b A) : Reversible Γ c b (fun i => (A i)⁻¹) := by
  constructor
  · exact @w.backward
  · simp only [inv_inv]
    exact @w.forward

theorem Reversible.mul (w : Reversible Γ c b A) (v : Reversible Γ c b B) :
    Reversible Γ c b (fun i => A i * B i) := by
  constructor
  · intro β Δ e u y hy γ Θ d t j hj
    exact Operates.after (c := c) (b := b) (f := fun i => A i) (g := fun i => B i)
      w.forward v.forward e u y (@hy) d t j hj
  · simp only [mul_inv_rev]
    intro β Δ e u y hy γ Θ d t j hj
    exact Operates.after (c := c) (b := b) (f := fun i => ⇑((B i)⁻¹)) (g := fun i => ⇑((A i)⁻¹))
      v.backward w.backward e u y (@hy) d t j hj

theorem Reversible.commutator (w : Reversible Γ c b A) (v : Reversible Γ c b B) :
    Reversible Γ c b (fun i => ⁅A i,B i⁆) :=
  ((w.mul v).mul w.inv).mul v.inv

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
