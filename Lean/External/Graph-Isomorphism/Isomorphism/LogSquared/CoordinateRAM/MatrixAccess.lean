module

public import Isomorphism.LogSquared.CoordinateRAM.DirectionTable
public import Isomorphism.LogSquared.CoordinateRAM.SumForms

@[expose] public section

/-! # Apply a translation from its ambient matrix and its displayed direction -/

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

def MatrixAccess (Γ : Formula.Context α)
    (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (B : α → Format)
    (ρ : ∀ i, SL(m i+2,(B i).K) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i))) :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ g : ∀ z, SL(m (e z)+2,(B (e z)).K),
      ModelPlay.Grid Δ (fun z => B (e z)) (fun z => m (e z)+2) (fun z => (g z).val) →
      ∀ y : ∀ z, Dual (K (e z)) (V (e z)),
        Entries Δ (fun z => c (e z)) (fun z => b (e z)) y →
        Entries Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => ρ (e z) (g z) (y z))

theorem MatrixAccess.pull (w : MatrixAccess Γ c b B ρ) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (u : Inclusion Γ Δ e) :
    MatrixAccess Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => B (e z)) (fun z => ρ (e z)) := by
  intro γ Θ d v g hg y hy δ Ξ a o r hr
  exact w _ (chain u v) g hg y (@hy) a o r hr

variable (s : Space Γ B (fun i => m i+2)) (w : MatrixAccess Γ c b B ρ)
    (hj : Num Γ j) (ht : Num Γ (fun i => t i+2)) (h : ∀ i, Carries (ρ i) (j i) (τ i))
include s w hj ht h

theorem translate (d : ∀ i, Fin (t i+2) → (B i).K)
    (hd : Line Γ B (fun i => t i+2) d) (hx : Entries Γ c b x) :
    Entries Γ c b (fun i => move (τ i) (d i) (x i)) := by
  choose g col eq using fun i => column_move (τ i) (ρ i) (h i) (d i)
  have hg := translationGrid s hd ht hj g col
  have he : (fun i => ρ i (g i) (x i)) = (fun i => move (τ i) (d i) (x i)) :=
    funext fun i => congrArg (fun A => A (x i)) (eq i)
  rw [← he]
  intro β Δ e u r hr
  exact w id (Δ := Γ) ⟨id,fun _ _ => rfl⟩ g hg x (@hx) e u r hr

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
