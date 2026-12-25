module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSquareTable

@[expose] public section

/-! # Lift a matrix unit by the measured section of a split quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace OldTape
open Module GI.RAM.Quartic GI.FiniteAlgebra GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates.Decompose

variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (C : ∀ i, SplitColumns (K i) (U i) (W i) (R i))
    (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (C i).order.length))
    (h : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (C i).block))

section
variable {F V D I : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup D] [Module F D] (z : SplitColumns F V D I)
    (j k : Fin z.size)

def liftUnit : End F V := z.inc.comp ((Units.matrix z.quotientBasis j k).comp z.q)

theorem lift_apply (x : V) :
    z.q (liftUnit z j k x) = Units.matrix z.quotientBasis j k (z.q x) :=
  z.same _

theorem lift_entry [Fintype I] [DecidableEq I] (r s : I) :
    LinearMap.toMatrixAlgEquiv z.basis (liftUnit z j k) r s =
      z.quotientBasis.repr (z.image s) k * z.basis.repr (z.inc (z.quotientBasis j)) r := by
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change z.basis.repr (z.inc (z.quotientBasis.repr (z.image s) k • z.quotientBasis j)) r = _
  rw [map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]

end
end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
