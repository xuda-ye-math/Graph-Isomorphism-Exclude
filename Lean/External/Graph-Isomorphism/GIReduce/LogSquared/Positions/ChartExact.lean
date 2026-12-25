module

public import GIReduce.LogSquared.Positions.ChartPlan

@[expose] public section

/-!
# Exact transport on the shifted branch, including all source symmetries
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)

open GI.FiniteAlgebra.Transport MulOpposite
attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] (c : GeneratorCoset S)

variable [DecidableEq S] (hi : Function.Injective η) (h : LinearLayout A w u r p)
    (main : CFSG) {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

variable (service : ∀ q : LinearQuestion F (pick D η fixedNames c hi h main).T
    (End F V) D.lifted.Point, q.Reply)

theorem exact_branch [Finite F] (hd : D.lifted.LocalCommutes R)
    (hc : RightSet (branch c) c.rep = Matches (permute D η r) (grid D η R x y E z r)) :
    answers ((recover D η fixedNames R x y z c hi h main b a).run service) =
      goal D η R x y z := by
  let : FiniteDimensional F V := Module.Finite.of_basis b
  let : FiniteDimensional F C := Module.Finite.of_basis a
  have hf := fixes D η fixedNames R x y E z c hc hd a
  have hs : goal D η R x y z ⊆ RightSet (branch c) c.rep := by
    rw [hc]
    exact survives D η R x y E z r
  have : (core D (inside D η c) (still D η fixedNames c) r).Normal := by
    unfold core
    infer_instance
  rw [recover]
  rw [Batches.Selection.plan_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (internal_generated _) (joinList_eq D η fixedNames c hi r) hf,
    Subgroup.subtype_range,← mixedSet_eq _ a (scalars D η R),← target_eq]
  exact Set.inter_eq_self_of_subset_right hs

theorem request_bounds :
    let plan := recover D η fixedNames R x y z c hi h main b a
    let d := Nat.card D.lifted.Point
    (plan.requests service).length ≤ 2^(rate*(LinearLayout.mass A w+u)) ∧
      (∀ q ∈ plan.requests service, q.generators.length ≤ d^2 ∧ q.dimension = n*n ∧
        q.source.length = m*n ∧ q.target.length = m*n) ∧
      (∀ v, plan.run service = some v → v.generators.length ≤ d^2) := by
  let T := pick D η fixedNames c hi h main
  have hk := joinList_eq D η fixedNames c hi r
  let L := subDomain D η c hi
  refine ⟨T.plan_count L.ρ L.points L.faithful L.covers
      (R.action.comap η) b (cyclicRows a x) (cyclicRows a ((R.move z 1).symm y))
      (branch c).subtype c.rep (internal c.generators) (joinList D η fixedNames c hi r) service
      (internal_generated c.generators) hk,?_,?_⟩
  · intro q hq
    simp only [recover,Batches.Selection.plan_requests] at hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    simpa only [cyclicRows_length] using T.question_size L.ρ L.points L.faithful L.covers
      (R.action.comap η) b (cyclicRows a x) (cyclicRows a ((R.move z 1).symm y))
      (branch c).subtype c.rep j
  intro v hv
  rw [pow_two]
  exact T.plan_length L.ρ L.points L.faithful L.covers
      (R.action.comap η) b (cyclicRows a x) (cyclicRows a ((R.move z 1).symm y))
      (branch c).subtype c.rep (internal c.generators) (joinList D η fixedNames c hi r) service hv

end Chart

end Mixed
end GI.LogSquared.Positions
end

