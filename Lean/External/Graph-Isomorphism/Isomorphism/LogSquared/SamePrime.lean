module

public import GIReduce.LogSquared.Positions.TreeDualChartTotal
public import Isomorphism.LogSquared.Light

@[expose] public section

/-!
# Mixed scalar transport over the characteristic of the heavy factors

Both the projected light service and the comparison on the independent
heavy product are installed. The count refers to the heavy recursive
comparisons alone. It does not price the other work of the scalar solver.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed
open GI.Position GI.Position.Batches
open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open GI.FiniteAlgebra.Transport GI.LogSquared.Models
open scoped Stack
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
variable [Fintype ι] [Fact p.Prime]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V)
    {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)

variable [DecidableEq G] (s : List A.ambient) (x y : V)


variable {e : ℕ} (field : Basis (Fin e) (ZMod p) F)

def samePrime : (D.node M h s b x y).Result :=
  fromHeavy D M h main s b x y (heavyService D h M b main c f x) field

theorem samePrime_joint :
    let z := samePrime D h M b main c f s x y field
    answers z.answer = (D.node M h s b x y).solutions ∧ BudgetTest.Short z.answer ∧
    allStackCost D h M b main c f s x y ≤
      2^(stackRate extra (comparisonRate threshold highThreshold) *
        (LinearLayout.mass A w+r^2+(u+2))) * (e*n^2+2)^184 := by
  intro z
  refine ⟨z.sound,z.short,?_⟩
  have hcost := allStackCost_price D h M b main c f s x y
  rwa [finrank_eq_card_basis field,Fintype.card_fin] at hcost

end Chart
end GI.LogSquared.Positions.Mixed
end
