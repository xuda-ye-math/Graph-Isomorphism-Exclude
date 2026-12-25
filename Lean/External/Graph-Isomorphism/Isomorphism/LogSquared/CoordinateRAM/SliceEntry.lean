module

public import Isomorphism.LogSquared.CoordinateRAM.SliceChart
public import GIMachine.Quartic.Affine.Scalars.Entry

@[expose] public section

/-! # Recover matrix entries without supplying a simple module isomorphism -/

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

include h dim M
theorem entry (x : ∀ i, End (E i) (V i))
    (hx : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (x i)))
    (r s : ∀ i, Fin (finrank (E i) (V i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (c i)).tests
      (LinearMap.toMatrixAlgEquiv ((t i).orderedBasis (Coordinates.fromBasis (b i)))
        (x i) (r i) (s i))) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let v := fun i => (t i).orderedBasis (d i) (s i)
  have hc := chart h dim M t
  have hv := (hc.vector (r := s) hs).congr
    (fun i => measured (t i) (d i) (v i))
  have hw : Word Γ (fun i => row ((t i).probes (d i)).tests (x i (v i))) := by
    apply (h.mul x _ hx hv).congr
    intro i
    rw [measured,Slice.Column.action]
  apply (hc.coefficient (v := fun i => x i (v i)) hw (r := r) hr).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
