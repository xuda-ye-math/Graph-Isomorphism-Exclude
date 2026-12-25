module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankSeed

@[expose] public section

/-! # Resolve the empty stack before any frame or comparison is constructed -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

open GI.LogSquared.Positions.Mixed.Passive GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.LogSquared.Positions.Mixed.FrameTree
open GI.FiniteAlgebra.Transport GI.LogSquared.Models

theorem null {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {z : Limits} {E : Envelope Y} (main : CFSG) (S : Passive.Inputs p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) (e : v.d = 0) :
    frameRun main S v h s = v.nullRun e := by
  rw [frameRun,dite_eq_right (show ¬ 0 < v.d from Nat.not_lt.mpr e.le)]

theorem zero {p r d : ℕ} [Fact p.Prime] {Y B : Type} [Fintype Y] [DecidableEq Y]
    (A : RootFamily p r) (j : Cyclic (ZMod p) (Full A.T Y) d B)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)
    (main : CFSG) (c : CoverFacts) (f : PolarFacts) (e : d = 0) :
    (A.compare j hs main c f).result.answer = GI.Tables.Subset.whole j.seeds.entries := by
  unfold RootFamily.compare RootFamily.answer RootFamily.run
  dsimp only
  erw [null _ _ _ _ _ (show (A.raise.input j).d = 0 from e)]
  rfl

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {u : Stored d} {w : ProductWork u}

theorem rankZero (s : StackRead.Setup w) (l : Reached d) (g : l.Batch)
    (h : (s.task l g).same) (e : (s.task l g).left.1 = 0) :
    ((s.task l g).call h).answer = GI.Tables.Subset.whole (heavySeeds a.D).entries := by
  let _ := s.prime
  let _ := s.finite
  let _ := s.algebra
  rw [s.same l g h]
  unfold Setup.comparison
  rw [compareRows_zero _ _ _ _ _ _ _ _ _ e]
  exact zero (heavyFamily a.D d.layout)
    (rowJob a.D d.layout u.model s.basis (s.task l g).first ((s.task l g).second h))
    (row_solvable a.D d.layout u.model s.basis (s.task l g).first ((s.task l g).second h))
    s.main s.covers s.polar (by rw [e,zero_mul,mul_zero])

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
