module

public import GIReduce.LogSquared.Coordinates.SliceFrame
public import GIMachine.Quartic.Affine.Nonunit.Result
public import GIMachine.Quartic.Affine.Twisted.Complete

@[expose] public section

/-! # Multiplication on both sides of every displayed algebra basis element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)

variable (x : ∀ i, A i) (hx : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (x i)))

include h hx

theorem products : Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
    ((Coordinates.fromBasis (b i)).gens.map fun y => x i * y * x i)) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let k := fun i => (d i).gens.length
  let y := fun z : Σ i, Fin (k i) => (d z.1).gens.get z.2
  let X := fun z : Σ i, Fin (k i) => x z.1
  have hy := all_rows (xs := fun i => (d i).gens) (cs := fun i => (d i).tests) h.width h.basis
  have Xw := hx.liftFin k
  have hw := (h.liftFin k).mul (fun z => X z * y z) X ((h.liftFin k).mul X y Xw hy) Xw
  exact map_rows (I := A) (l := fun i => (d i).gens) (cs := fun i => (d i).tests)
    (fun i a => x i * a * x i) h.height hw

theorem inner : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
    (Cut.inner (Coordinates.fromBasis (b i)) (x i))) := by
  let d := fun i => Coordinates.fromBasis (b i)
  have hs := solve d d (fun i => LinearMap.mulLeftRight (ZMod (p i)) (x i,x i))
    x h.prime h.width h.width h.basis (products h x hx) hx
  exact Nonunit.default_zero (fun i => (d i).tests) _ h.width hs

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
