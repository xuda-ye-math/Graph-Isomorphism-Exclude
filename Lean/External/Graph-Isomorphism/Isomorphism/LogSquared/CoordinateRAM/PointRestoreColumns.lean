module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTower

@[expose] public section

/-! # Extract the two native matrices column by column -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.RAM.ShortRead
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination


variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
include h hn in
theorem readBoth (f : ∀ i, V i ≃ₗ[K i] V i) (hf : BlockRun.Forward c b f Γ) :
    TensorPlay.Read Γ b c f ∧ TensorPlay.Read Γ b c (fun i => (f i).symm) := by
  have one (s : ∀ i, Fin (n i))
      (hs : Num Γ (fun i => (s i).val)) :=
    applyBoth c h hn f hf (fun i => c i (s i)) (TowerReduction.axis c h hn s hs)
  constructor
  · intro r s hr hs
    exact TowerReduction.extract c h.size (fun i => f i (c i (s i))) (one s hs).1 r hr
  intro r s hr hs
  exact TowerReduction.extract c h.size (fun i => (f i).symm (c i (s i))) (one s hs).2 r hr

include h hn in
theorem readActions (f : ∀ i, V i ≃ₗ[K i] V i) (hf : BlockRun.Forward c b f Γ) :
    ActionAccess b c Γ f ∧ ActionAccess b c Γ (fun i => (f i).symm) := by
  unfold BlockRun.Forward at hf
  constructor
  · intro β Δ a inc
    exact (readBoth (fun i => c (a i)) (h.weaken inc) (hn.weaken inc)
      (fun i => f (a i)) (hf.weaken inc)).1
  intro β Δ a inc
  exact (readBoth (fun i => c (a i)) (h.weaken inc) (hn.weaken inc)
    (fun i => f (a i)) (hf.weaken inc)).2

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
