module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackJobs
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerChart

@[expose] public section

/-! # Reduce comparison to the actual tower rows and equal-rank calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead

open GI.FiniteAlgebra.ExtensionRows
variable {t : α → Task} {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Algebra (ZMod (p i)) (t i).K]
    (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (t i).K)

def Input (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Module (ZMod (p i)) (t i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (t i).K)
  let a := fun i => Coordinates.fromBasis (tower (b i) (t i).a)
  ScalarChart Γ b a (fun i => (t i).a) ∧
    Word Γ (fun i => Elimination.rows (a i).tests (t i).xs) ∧
    Word Γ (fun i => Elimination.rows (a i).tests (t i).ys) ∧
    EqualCalls Γ t a

theorem read (h : Input (t := t) b Γ) : Word Γ (fun i => (t i).word) := by
  let _ : ∀ i, Module (ZMod (p i)) (t i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (t i).K)
  let _ : ∀ i, IsScalarTower (ZMod (p i)) (t i).K (t i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  unfold Input at h
  exact (lists (t := t) h.1 h.2.1 h.2.2.1).read h.2.2.2

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
