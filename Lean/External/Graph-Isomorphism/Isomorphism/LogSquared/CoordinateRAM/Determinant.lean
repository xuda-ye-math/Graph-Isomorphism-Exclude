module

public import Isomorphism.LogSquared.CoordinateRAM.FormApply
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-! # Testing the vanishing of a two-by-two minor over the scalar field -/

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

open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Image

def Scalar (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (x : ∀ i, K i) :=
  Word Γ (fun i => row (Coordinates.fromBasis (c i)).tests (x i))

theorem determinant (hc : Nonunit.Visible Γ c) {x y z t : ∀ i, K i}
    (hx : Scalar Γ c x) (hy : Scalar Γ c y) (hz : Scalar Γ c z) (ht : Scalar Γ c t) :
    Num Γ (fun i => bit (x i * t i = y i * z i)) := by
  apply (Principal.equal_num (hc.mul x t hx ht) (hc.mul y z hy hz)).congr
  intro i
  have hi : Function.Injective (row (Coordinates.fromBasis (c i)).tests) :=
    Codec.nat.list.injective.comp (values_injective (Coordinates.fromBasis (c i)))
  exact congrArg bit (propext hi.eq_iff)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
