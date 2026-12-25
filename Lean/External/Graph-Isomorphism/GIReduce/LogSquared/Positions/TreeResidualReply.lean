module

public import GIReduce.LogSquared.Positions.TreeResidualTarget

@[expose] public section

/-!
# Restore a short complete cyclic answer from one comparison on the supplement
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

variable (c : GeneratorCoset S) (he : c.solutions =
  commonTest D f hi s hs J R b x y r₁ t Test.familyCap field a)

open GI.FiniteAlgebra.Transport
variable (main : CFSG) (hj : ∀ g ∈ listGroup c.generators, ∀ i ∉ J, f g i = 1)
    (U : Subgroup (listGroup c.generators))
    (hu : (sourceNames D f c).core t ⊔ U = ⊤)

include he main hj hu in
def residualReply (q : Stack.Reply (U.subtype ⁻¹' residualSet R x y c)) :
    Stack.Reply (mixedSet R.action C x y) := by
  let _ := Finite.of_injective _ (labelDomain D f hi).faithful
  let v := adjoinReply _ U (sourceList D f hi c t) (sourceList_eq D f hi c t) hu
    _ (residual_invariant D f hi s hs J R b x y r₁ t field a c he main hj) q
    ((labelDomain D f hi).restrict (listGroup c.generators))
  refine ⟨Dispatch.Result.shift (listGroup c.generators).subtype c.rep v.answer,?_,?_⟩
  · rw [Dispatch.Result.shift_exact,v.sound]
    exact residual_image D f hi s hs J R b x y r₁ t field a c he
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hd
    rw [List.length_map]
    exact (v.short z hz).trans (Subgroup.card_le_card_group _)

end Chart

end Mixed
end GI.LogSquared.Positions
end

