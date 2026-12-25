module

public import Isomorphism.LogSquared.LightRAM.UnitRows

@[expose] public section

/-! # The columns of the faithful algebra action on expanded basis vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches.Context.PrimeSpan
open GI.Position.Batches.Context (coeffAction)
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

namespace Visible
variable (h : Visible aux Γ x)
include h

omit h in
private theorem atIndex {p n k : ℕ} [Fact p.Prime] {K V : Type} [Field K]
    [AddCommGroup V] [Algebra (ZMod p) K] [Module (ZMod p) V] [Module K V]
    [IsScalarTower (ZMod p) K V] (b : Basis (Fin k) (ZMod p) K) (c : Basis (Fin n) K V)
    (j : Fin (n*k)) : tower b c j = b j.modNat • c j.divNat := by
  rw [tower,Basis.reindex_apply,Basis.smulTower'_apply]
  rfl

theorem expandedAxis (j : ∀ i, Fin ((x i).N.n * (x i).B.k))
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector (tower (x i).B.e (x i).N.b (j i))) := by
  obtain ⟨a,d⟩ := TowerReduction.splitIndex h.field.size j hj
  have col := Nonunit.basis_row (fun i => (x i).B.e) (fun i => (j i).modNat)
    h.data.prime h.field.size d
  have w := h.basis _ a
  apply (TowerReduction.smul (fun i => (x i).N.b) h.field h.data.n _ _
    col (w.congr fun i => (x i).vector_eq _)).congr
  intro i
  rw [Job.vector_eq,atIndex]
  rfl

theorem primeColumn (j : ∀ i, Fin ((x i).N.m * (x i).B.k))
    (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => Elimination.row (x i).native.tests
      ((x i).coeffRep ((x i).coeffBasis (j i)) (v i))) := by
  obtain ⟨a,d⟩ := TowerReduction.splitIndex h.field.size j hj
  have col := Nonunit.basis_row (fun i => (x i).B.e) (fun i => (j i).modNat)
    h.data.prime h.field.size d
  have w := h.multiply _ a v hv
  apply (TowerReduction.smul (fun i => (x i).N.b) h.field h.data.n _ _
    col (w.congr fun i => (x i).vector_eq _)).congr
  intro i
  apply congrArg (Elimination.row (x i).native.tests)
  rw [Job.coeffBasis,Basis.map_apply,atIndex]
  exact (smul_assoc ((x i).B.e (j i).modNat) (op ((x i).N.a (j i).divNat)) (v i)).symm

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
