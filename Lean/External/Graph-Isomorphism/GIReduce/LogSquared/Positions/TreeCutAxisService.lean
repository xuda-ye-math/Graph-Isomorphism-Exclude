module

public import GIReduce.LogSquared.Positions.TreeCutAxisAction
public import GIReduce.Algebra.Finite.Selection.Run
public import GIReduce.Algebra.Finite.Affine.Transport

@[expose] public section

/-!
# Compute the exact vector correction using the solvable dispatcher
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections GI.Service GI.LogSquared.Classical.Natural
variable {p : ℕ} [Fact p.Prime] {G P V : Type} [Group G] [DecidableEq G]
    [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (v w : V)
    (c : GeneratorCoset G) (hc : c.solutions = axes ρ v w)
    (D : Domain G P) (a : Coordinates (ZMod p) V)

def axisFrame : Dispatch.Frame p P where
  G := Tail.group c
  V := rowSpan (ZMod p) [v]
  finite := Module.finite_of_finite (ZMod p)
  π := (D.restrict (Tail.group c)).ρ
  faithful := (D.restrict (Tail.group c)).faithful
  points := D.points
  full := D.covers
  gens := Tail.gens c D.member_iff
  generated := Tail.top c D.member_iff
  action := axisAction ρ v w c hc
  coords := a.inside [v]
  solvable := solvable_axis ρ v w c hc

def axisTask : Dispatch.Affine (axisFrame ρ v w c hc D a) :=
  let x := axisEquation ρ v w c hc
  ⟨x.delta,x.law,x.target⟩

def axisRun := (axisTask ρ v w c hc D a).solve (Dispatch.effective p P)

theorem axis_work : (axisRun ρ v w c hc D a).work ≤ 2^30 := by
  apply ((axisTask ρ v w c hc D a).solve_work _).trans
  apply Nat.pow_le_pow_left
  rw [Dispatch.Frame.dimension_eq]
  exact Nat.add_le_add_right (axis_rank (ZMod p) v) 1

def solvedAxis : Stack.Reply (Tail.smaller c ρ.vectors v w) := by
  let L := D.restrict (Tail.group c)
  let r := axisRun ρ v w c hc D a
  letI := Finite.of_injective _ D.faithful
  refine ⟨retain L.ρ L.points r.answer,?_,?_⟩
  · exact (retain_correct L.ρ L.points L.faithful L.covers r.answer).trans
      (r.correct.trans (axis_equation ρ v w c hc))
  · intro t ht
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact (compressWith_order (GI.Sift.fastMember_correct L.ρ L.faithful L.points L.covers)
      z.generators).trans (Subgroup.card_le_card_group _)

end Cut

end Mixed
end GI.LogSquared.Positions
end

