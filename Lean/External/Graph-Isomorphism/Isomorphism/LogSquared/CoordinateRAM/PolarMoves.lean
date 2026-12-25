module

public import Isomorphism.LogSquared.CoordinateRAM.PolarRestrict

@[expose] public section

/-! # Supply each indexed action in both rational projection sums -/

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

open GI.FiniteAlgebra GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open TensorPlay (Reversible Operates IndexedOps Entries PolarRow)
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}

variable {G : α → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, ProjectiveRight (K i) (G i) (Dual (K i) (V i))}
    {H : ∀ i, Polar.Heads (Q i) (G i)}
    (C : ∀ i, GI.LogSquared.Classical.Polar.Chart (P i))

variable [∀ i, Algebra (ZMod (B i).p) (B i).K] [∀ i, Module (ZMod (B i).p) (W i)]
    [∀ i, IsScalarTower (ZMod (B i).p) (B i).K (W i)]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)

variable {r : ∀ i, (B i).K × (B i).K}
    (d : Slides Γ c b E ρ H) (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (t : ∀ i, CoverTable (W i))
    (ht : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows))
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2))

include d h s hx hy

include base ht in
theorem centerMoves :
    IndexedOps Γ c b (m := fun i => (t i).rows.length) (fun i j =>
      act (Polar.operators (ρ i) (H i) (P i) (C i))
        ((t i).rows.get j - Polar.probe (P i) (l i) (r i) ((t i).rows.get j) •
          Polar.axis (P i) (r i))) := by
  intro β Δ e u j hj
  let z := fun y => (t (e y)).rows.get (j y)
  have hz : Line Δ (fun y => B (e y)) (fun y => m (e y)) (fun y => E (e y) (z y)) :=
    (ht.pull e u.port u.value).get j hj
  have hm := centered (r := fun y => r (e y)) (fun y => l (e y)) (fun y => base (e y))
    (h.pull u) (s.pull u) (hx.weaken u) (hy.weaken u) hz
  have g := (d.pull u).motion (fun y => C (e y)) (h.pull u) (s.pull u) hm
  intro γ Θ f v y hv δ Ξ a o k hk
  exact g.forward f v y (@hv) a o k hk

open GI.LogSquared.Coordinates.Native.Descent

theorem axisMoves :
    IndexedOps Γ c b (m := fun i => (B i).p) (fun i j =>
      act (Polar.operators (ρ i) (H i) (P i) (C i))
        (primeIndex (B i).p j • Polar.axis (P i) (r i))) := by
  intro β Δ e u j hj
  have hm := parallel (r := fun y => r (e y)) (h.pull u) (s.pull u).space
    (hx.weaken u) (hy.weaken u) j hj
  have g := (d.pull u).motion (fun y => C (e y)) (h.pull u) (s.pull u) hm
  intro γ Θ f v y hv δ Ξ a o k hk
  exact g.forward f v y (@hv) a o k hk

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
