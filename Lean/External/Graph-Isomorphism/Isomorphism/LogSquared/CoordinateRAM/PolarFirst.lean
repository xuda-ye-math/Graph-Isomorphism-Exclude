module

public import Isomorphism.LogSquared.CoordinateRAM.PolarTail

@[expose] public section

/-! # Select the first hyperbolic pair in the inherited square order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}

variable (s : Ground Γ B m A Q E) (t : ∀ i, CoverTable (W i))
    (ht : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows))

include s ht in
theorem firstPlane [∀ i, Finite (W i)] (hq : ∀ i, nonsingular (Q i))
    (hd : ∀ i, 3 ≤ finrank (B i).K (W i)) :
    PlaneRows Γ B m E (fun i => PlaneScan.first (Q i) (t i).rows (t i).all (hq i) (hd i)) := by
  let l := fun i => (t i).rows.product (t i).rows
  let n := fun i => (l i).length
  obtain ⟨hx,hy⟩ := pairViews ht
  have u : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have x : Line (Γ.bindFin n) (fun z => B z.1) (fun z => m z.1)
      (fun z => E z.1 ((l z.1).get z.2).1) := hx.entries
  have y : Line (Γ.bindFin n) (fun z => B z.1) (fun z => m z.1)
      (fun z => E z.1 ((l z.1).get z.2).2) := hy.entries
  have d := s.pull u
  have f := d.space.field
  have test : Num (Γ.bindFin n) (fun z =>
      bit (PlaneScan.test (Q z.1) ((l z.1).get z.2) = true)) := by
    apply (bit_and ((d.form x).eq f.null f)
      (bit_and ((d.form y).eq f.null f) ((d.pair x y).eq f.unit f))).congr
    intro z
    simp only [PlaneScan.test,decide_eq_true_eq]
  obtain ⟨j,hj,he⟩ := Image.find_some (l := l) (q := fun i => PlaneScan.test (Q i))
    hx.count test (fun i => PlaneScan.found (Q := Q i) (t i).rows (t i).all (hq i) (hd i))
  constructor
  · apply (hx.get j hj).congr
    intro i
    change packRow (B i).pack (E i ((l i).get (j i)).1) = _
    rw [he i]
  · apply (hy.get j hj).congr
    intro i
    change packRow (B i).pack (E i ((l i).get (j i)).2) = _
    rw [he i]

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
