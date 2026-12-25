module

public import GIReduce.LogSquared.Positions.TreeLockCorrect

@[expose] public section

/-!
# Separation on a common candidate for the initial product under the classification cover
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
    (P : Subgroup S) [Group.IsPerfect P] (hp : P ≤ listGroup c.generators)
    (hm : (productNamed D).movement (P.map f) ≤ 4*t)

include he hp hm in
theorem separate_common (main : CFSG) (hj : ∀ g ∈ P, ∀ i ∉ J, f g i = 1) :
    ∀ g ∈ P, g ∈ mixedSet R.action C x x := by
  let _ := Module.Finite.of_basis b
  let _ := Module.Finite.of_basis a
  let _ := Module.Finite.of_basis field
  let _ : Finite F := Module.finite_of_finite (ZMod p)
  have hJ : ∀ y ∈ P.map f, ∀ i ∉ J, y i = 1 := by
    rintro _ ⟨g,hg,rfl⟩
    exact hj g hg
  obtain ⟨B,hb,hcover,_⟩ := covered_product D J r₁ t Test.familyCap (P.map f) hJ hm
  have hB : P ≤ (complementMap D f B).ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact Prod.ext (funext fun i => hcover (f g) (Subgroup.mem_map_of_mem f hg)
      i.val i.property) rfl
  exact correct_locked D f hi B R x t (batchSection D f hi s hs B R b x field a) P hB
    (fun g hg => common_source D f hi s hs J R b x y r₁ t Test.familyCap field a
      c he B hb g (hp hg)) main hm

end Chart

end Mixed
end GI.LogSquared.Positions
end

