module

public import GIReduce.LogSquared.Positions.TreeResidualDescent

@[expose] public section

/-!
# The initial product requires at most one strict-gap call after the common test
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (J : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

open Batch
variable (r₁ t k : ℕ)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

structure Residual where
  candidate : GeneratorCoset S
  group : Subgroup (listGroup candidate.generators)
  gap : Strict (sourceNames D f candidate) t group

def response (z : Residual D f t) :=
  Stack.Reply (z.group.subtype ⁻¹' residualSet R x y z.candidate)

variable (main : CFSG)
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser ((sourceNames D f c).core t))
    (w : Stack.Reply (commonTest D f hi s hs Finset.univ R b x y r₁ t Test.familyCap field a))

def finishInitial :
    Query (response D f R x y t) (Stack.Reply (mixedSet R.action C x y)) := by
  have hw := w.sound
  cases h : w.answer with
  | none =>
    rw [h] at hw
    refine .done ⟨none,Set.eq_empty_of_forall_notMem (fun g hg => ?_) |>.symm,by simp [BudgetTest.Short]⟩
    have hv := common_necessary D f hi s hs Finset.univ R b x y r₁ t Test.familyCap field a hg
    rw [← hw] at hv
    exact hv
  | some c =>
    rw [h] at hw
    let P := (labelDomain D f hi).restrict (listGroup c.generators)
    let U := Batch.descend (sourceNames D f c) t (pick c) P
    have hd := Batch.descend_spec (sourceNames D f c) t P (pick c)
    exact .ask ⟨c,U,hd.2.2⟩ fun q => .done
      (residualReply D f hi s hs Finset.univ R b x y r₁ t field a c hw main
        (fun _ _ i h => False.elim (h (Finset.mem_univ i))) U hd.1 q)

theorem residual_count (g : ∀ j, response D f R x y t j) :
    ((finishInitial D f hi s hs R b x y r₁ t field a main pick w).requests g).length =
      if w.answer.isSome then 1 else 0 := by
  rcases w with ⟨_ | c,hw,hl⟩ <;> rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

