module

public import Isomorphism.LogSquared.CoordinateRAM.SumMoves

@[expose] public section

/-! # Execute a full projection with no section or character table as input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}
open GI.LogSquared.Coordinates.Native.TensorIndex
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime] {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}


open TensorPlay
variable {ρ : ∀ i, SL(m i+2,(B i).K) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i))}
    {τ : ∀ i, Full (t i+1) (B i).K (K i) (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

variable (s : Space Γ B (fun i => m i+2)) (w : MatrixAccess Γ c b B ρ)
    (hj : Num Γ j) (ht : Num Γ (fun i => t i+2)) (h : ∀ i, Carries (ρ i) (j i) (τ i))
include s w hj ht h

variable (hc : Nonunit.Visible Γ c) (hx : Entries Γ c b x)
include hc hx

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

variable [∀ i, Fintype (B i).K]
include base

theorem readProjection (le : ∀ i, t i+2 ≤ m i+2) :
    Entries Γ c b (fun i => projection (l i) (τ i) (x i)) := by
  let y := fun i => collected (B i).table (l i) (τ i) (x i)
  have he : (fun i => projection (l i) (τ i) (x i)) =
      (fun i => differences (B i).p (τ i) (y i)) :=
    funext fun i => project_sums (B i).table (l i) (τ i) (x i)
  rw [he]
  have hy : Entries Γ c b y := by
    intro β Δ e u k hk
    exact readCollection s (@w) hj ht h hc (@hx) l base le e u k hk
  intro β Δ e u k hk
  exact readDifferences s (@w) hj ht h hc (@hy) e u k hk

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
