module

public import Isomorphism.LogSquared.InductionRAM.Route

@[expose] public section

/-! # The outer table tests the original pair of vectors -/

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
set_option maxHeartbeats 800000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Source GI.Position.Batches GI.Tables
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.LogSquared.DigitRAM GI.LogSquared.DigitRAM.Fiber
open GI.FiniteAlgebra.Transport
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (v w : u.M.V)

theorem outerValid : (outerJob main r u K cv pol o v w).Valid := by
  constructor
  · change Rectangle (Tables.entries (grid main r u K cv pol o v w).cell)
    intro i i' l l' g h t hg hh ht
    erw [entries] at hg hh ht ⊢
    exact (last main r u).child.action.vectors.act_ternary hg hh ht
  · change ∀ (i l : (last main r u).Row) (g h : (last main r u).child.G),
      ScalarTable.joint (B main r u) g = ScalarTable.joint (B main r u) h →
      g ∈ Tables.entries (grid main r u K cv pol o v w).cell i l →
      h ∈ Tables.entries (grid main r u K cv pol o v w).cell i l
    intro i l g h e hg
    erw [entries,Set.mem_ofPred_eq] at hg ⊢
    have hk : h * g⁻¹ ∈ (ScalarTable.joint (B main r u)).ker := by
      erw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    erw [ScalarTable.joint_kernel] at hk
    have H := ((last main r u).child.action.left_eq_one _).mp hk.1 ((last main r u).row v i)
    calc
      _ = (last main r u).child.action.act (h * g⁻¹ * g) ((last main r u).row v i) := by
        rw [inv_mul_cancel_right]
      _ = _ := by rw [LinearRight.act_mul,H]; exact hg

theorem outerExact : answers ((outerJob main r u K cv pol o v w).answer K) =
    {g | u.M.action.act g v = w} := by
  apply ((outerJob main r u K cv pol o v w).correct K
    (outerValid main r u K cv pol o v w)).trans
  apply @Set.ext u.M.G
  intro g
  change (∀ i, (last main r u).route i g ∈ Tables.entries (grid main r u K cv pol o v w).cell
    i (((last main r u).outer.toPerm g)⁻¹ i)) ↔ u.M.action.act g v = w
  conv_lhs => enter [i]; erw [entries,RightAction.inv_toPerm_apply]
  exact (last main r u).compare u.hs v w g

end Survey
end GI.LogSquared.CentralRAM
end
