module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreOrdered
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerScalar
public import Isomorphism.LogSquared.CoordinateRAM.PointElimInverse

@[expose] public section

/-! # Read the actual inverse linear operator from the displayed forward columns -/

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
abbrev coded (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (Γ : Formula.Context α) (v : ∀ i, V i) :=
  Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i))

include h in
theorem viaTower (v : ∀ i, V i) (hv : coded c b Γ v) :
    ValueAccess b c Γ v := by
  intro β Δ a inc j hj
  unfold coded at hv
  have w := hv.weaken inc
  exact TowerReduction.extract (b := fun i => b (a i)) (fun i => c (a i))
    (h.size.weaken inc) (fun i => v (a i)) w j hj

include h hn in
theorem applyBoth (f : ∀ i, V i ≃ₗ[K i] V i) (hf : BlockRun.Forward c b f Γ)
    (v : ∀ i, V i) (hv : coded c b Γ v) :
    coded c b Γ (fun i => f i (v i)) ∧ coded c b Γ (fun i => (f i).symm (v i)) := by
  let t := fun i => tower (b i) (c i)
  let a := fun i => Coordinates.fromBasis (t i)
  let e := fun i => (f i).restrictScalars (ZMod (p i))
  have hd := Nonunit.basis_width t (hn.mul h.size)
  have ht := Nonunit.basis_rows t h.prime (hn.mul h.size)
  unfold BlockRun.Forward at hf
  exact ⟨GI.RAM.Quartic.Operators.eval a (fun i => (a i).tests) (fun i => (e i).toLinearMap)
    v h.prime hd hd ht hf hv,GI.RAM.Quartic.Operators.inverse a a e v h.prime hd hd ht hf hv⟩

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
