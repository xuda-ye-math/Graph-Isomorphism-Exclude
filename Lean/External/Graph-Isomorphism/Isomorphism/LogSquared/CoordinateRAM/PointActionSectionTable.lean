module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSectionUnit

@[expose] public section

/-! # Read the lifted matrix from one quotient coordinate and one section column -/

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

include v n h in
theorem liftTable (j k : ∀ i, Fin (C i).size)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (liftUnit (C i) (j i) (k i))) := by
  have d := Columns.quotient C v n h
  have u := d.vector (r := j) hj
  apply Spectral.Table.make v n
  intro β Δ e inc r s hr hs
  have q := Columns.column (fun z => C (e z)) (v.weaken inc) (n.weaken inc)
    (h.weaken inc) hs
  have x := (Columns.quotient (fun z => C (e z)) (v.weaken inc) (n.weaken inc)
    (h.weaken inc)).coefficient (v := fun z => (C (e z)).image (s z)) q
    (r := fun z => k (e z)) (hk.weaken inc)
  have y := Columns.sectionVector C v (w := fun i => (C i).quotientBasis (j i)) u inc r hr
  exact ((v.weaken inc).mul _ _ x y).congr fun z =>
    congrArg (row (Coordinates.fromBasis (b (e z))).tests)
      (lift_entry (C (e z)) (j (e z)) (k (e z)) (r z) (s z)).symm

end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
