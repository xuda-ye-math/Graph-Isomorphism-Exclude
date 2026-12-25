module

public import Isomorphism.LogSquared.CoordinateRAM.SliceEntry
public import Isomorphism.LogSquared.CoordinateRAM.AxisEncoding

@[expose] public section

/-! # Encode and invert the change of coordinates from algebra probes to matrix entries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    [∀ i, FiniteDimensional (E i) (V i)] [∀ i, Nontrivial (V i)]
    (dim : Num Γ (fun i => finrank (E i) (V i)))
    {k : α → ℕ} {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (E i)}
    (M : ScalarSpace Γ c (fun i => Coordinates.fromBasis (b i)))
    (t : ∀ i, (Slice.primitive (Coordinates.fromBasis (b i))).Column)


open GI.LogSquared.Coordinates.Native.TensorIndex
include h dim M

theorem packed (x : ∀ i, End (E i) (V i))
    (hx : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (x i))) :
    Word Γ (fun i => row (matrixTests (c i)
      ((t i).orderedBasis (Coordinates.fromBasis (b i))) (Coordinates.fromBasis (b i))).tests
      (x i)) := by
  let B := fun i => (t i).orderedBasis (Coordinates.fromBasis (b i))
  have w : Spectral.Table Γ c (fun i => List.finRange (finrank (E i) (V i)))
      (fun i => LinearMap.toMatrixAlgEquiv (B i) (x i)) := by
    apply Spectral.Table.make M.field (dim.congr fun _ => List.length_finRange.symm)
    intro β Δ e v r s hr hs
    exact entry (h.weaken v) (dim.weaken v) (M.weaken v) (fun z => t (e z))
      (fun z => x (e z)) (hx.weaken v) r s (Spectral.At.fin hr) (Spectral.At.fin hs)
  exact w.congr fun i => (TensorPlay.matrix_encoding (c i) (B i)
    (Coordinates.fromBasis (b i)) (x i)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
