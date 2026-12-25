module

public import Isomorphism.LogSquared.CentralRAM.Chart

@[expose] public section

/-! # The physical row order preserves joint visibility and exact scalar correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Homogeneous.Terminal (Visible)
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

theorem reordered {G H : Type} [Group G] [Group H] {n : ℕ}
    {μ : G →* H} {t : GI.Tables.Input G} (e : Fin n ≃ Fin t.rows) (h : Visible μ t) :
    Visible μ (Ordered.input t e) := by
  refine ⟨?_,fun i j b hb => h.stable (e i) (e j) b hb⟩
  intro g hg
  have a := MonoidHom.mem_ker.mp (h.fixed hg)
  apply Equiv.Perm.ext
  intro i
  change e.symm (t.action.toPerm g (e i)) = i
  rw [a]
  exact e.symm_apply_apply i

open GI.FiniteAlgebra.Transport
namespace Table
variable (y : ChiefJob) (x : y.N.VectorPair) (A : Pack y.N.initial Chief.tablePower r)
local instance nonzero : Nontrivial y.N.V := y.N.dimension_pos_iff.mp y.D.positive

theorem visible : Visible (ScalarTable.joint A) (y.input x) :=
  reordered (t := MatchTable.input (joined y.D y.covers y.main) x y.localEntries)
    (n := (Physical.rows y.D y.covers y.main).length) (Physical.order y.D y.covers y.main)
    (joint_visible y.D y.main y.covers A x y.localEntries)

theorem rows : (y.input x).rows ≤ y.N.action.weight ^ (132+widthPower) :=
  (Physical.row_count y.D y.covers y.main).trans_le (bounds y.D y.covers y.main).1

theorem projective (a : y.N.Raw) (ha : (y.input x).Good (Fintype.card y.P) a) :
    answers a ⊆ y.N.projectiveSet x.source x.target := by
  have eq := ha.1.trans (Physical.solutions y.D y.covers y.main x y.localEntries)
  exact (eq.trans (MatchTable.solutions (joined y.D y.covers y.main) x y.localEntries)).le.trans
    (MatchTable.projective (joined y.D y.covers y.main) x)

theorem good (a : y.N.Raw) (ha : (y.input x).Good (Fintype.card y.P) a) :
    x.Good (GI.Vector.Affine.Frame.Coordinate.finish y.D.simple x a) :=
  MatchTable.correct (joined y.D y.covers y.main) x y.localEntries y.D.simple a
    ⟨ha.1.trans (Physical.solutions y.D y.covers y.main x y.localEntries),ha.2⟩
end Table

end GI.LogSquared.CentralRAM
end
