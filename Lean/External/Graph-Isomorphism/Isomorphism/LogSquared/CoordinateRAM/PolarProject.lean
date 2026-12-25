module

public import Isomorphism.LogSquared.CoordinateRAM.IndexedOps

@[expose] public section

/-! # Read a rational projector by two bounded sums of translation actions -/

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

open GI.LogSquared.Classical GI.LogSquared.Models GI.LogSquared.Coordinates.Native.Descent
variable {q : α → ℕ} [∀ i, Fact (q i).Prime] {W : α → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (q i)) (W i)]
    (ρ : ∀ i, Multiplicative (W i) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i)))
    (l : ∀ i, Dual (ZMod (q i)) (W i)) (d : ∀ i, W i) (w : ∀ i, CoverTable (W i))

theorem polarProject [∀ i, Fintype (W i)] (hc : Nonunit.Visible Γ c) (hq : Num Γ q)
    (hw : Num Γ (fun i => (w i).rows.length))
    (u : IndexedOps Γ c b (m := fun i => (w i).rows.length) (fun i j =>
      act (ρ i) ((w i).rows.get j - l i ((w i).rows.get j) • d i)))
    (v : IndexedOps Γ c b (m := q) (fun i j => act (ρ i) (primeIndex (q i) j • d i))) :
    Operates Γ c b (fun i => project (ρ i) (l i) (d i)) := by
  let f := fun i x => polarGather (ρ i) (l i) (d i) (w i) x
  let g := fun i x => polarDifferences (ρ i) (d i) (q i) x
  have hf : Operates Γ c b f := by
    intro β Δ e t y hy γ Θ a o k hk
    exact u.total hc hw e t y (@hy) a o k hk
  have hg : Operates Γ c b g := by
    intro β Δ e t y hy γ Θ a o k hk
    exact IndexedOps.total (m := q) (A := fun i j y => y - act (ρ i) (primeIndex (q i) j • d i) y)
      (c := c) (b := b) (v.difference hc) hc hq e t y (@hy) a o k hk
  have he : (fun i => ⇑(project (ρ i) (l i) (d i))) = (fun i y => g i (f i y)) :=
    funext fun i => funext fun y => polarProject_eq (ρ i) (l i) (d i) (w i) y
  rw [he]
  intro β Δ e t y hy γ Θ a o k hk
  exact Operates.after (g := f) (f := g) (@hg) (@hf) e t y (@hy) a o k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
