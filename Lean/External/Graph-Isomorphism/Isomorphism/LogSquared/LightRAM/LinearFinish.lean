module

public import Isomorphism.LogSquared.LightRAM.LinearKernel

@[expose] public section

/-! # Transfer the kernel tape along a pointwise identification of ordered lists -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay
namespace LinearTests
open BlockRun
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
    [∀ i, DecidableEq (K i)]
open GI.RAM.Quartic.Elimination


theorem finish (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (gs : ∀ i, List (V i →ₗ[K i] K i)) (hm : Num Γ (fun i => (gs i).length))
    (test : Family c b gs Γ)
    (xs ys : ∀ i, List (V i))
    (eq : ∀ i, BlockRun.retained (gs i) (xs i) = ys i)
    (hx : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (ys i)) := by
  rw [← funext eq]
  exact run c h hn gs hm test xs hx

end LinearTests

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
