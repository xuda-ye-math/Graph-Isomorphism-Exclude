module

public import Isomorphism.LogSquared.LightRAM.RowClosure
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerReduce
public import GIMachine.Quartic.Elimination.Reduce

@[expose] public section

/-! # Reduce over the native field by complete blocks of prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {α : Type} {Γ : Formula.Context α}

open Elimination

namespace AlgebraRound

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (a : ∀ i, Basis (Fin (n i)) (K i) (V i))


variable (h : Nonunit.Visible Γ c) (hn : Num Γ n)
include h hn

omit [∀ i, DecidableEq (K i)] in
theorem fieldSpace : ScalarSpace Γ c (fun i => Coordinates.fromBasis (tower (c i) (a i))) := by
  refine ⟨h,Nonunit.basis_width _ (hn.mul h.size),?_⟩
  intro β Δ e inc r v hr hv
  exact TowerReduction.smul (fun i => a (e i)) (h.weaken inc) (hn.weaken inc) r v hr hv

theorem reduce (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (c i) (a i))).tests (l i)))
    (v : ∀ i, V i)
    (hv : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (tower (c i) (a i))).tests (v i))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (tower (c i) (a i))).tests
      (FiniteAlgebra.reduceRows (l i) (Coordinates.fromBasis (a i)).tests (v i))) := by
  have q := fieldSpace a h hn
  let ds := fun i => (Coordinates.fromBasis (tower (c i) (a i))).tests
  apply (Elimination.reduceRows ds (fun i => expand (c i) (l i)) v h.prime q.width
    (q.expand hl) hv).congr
  intro i
  exact congrArg (Elimination.row (ds i)) (TowerReduction.tower_reduce (c i) (a i) (l i) (v i))

end AlgebraRound

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
