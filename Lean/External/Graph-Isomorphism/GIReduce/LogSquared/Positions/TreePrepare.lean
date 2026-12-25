module

public import GIReduce.LogSquared.Positions.TreeSuccess

@[expose] public section

/-!
# Computing the normalized section from the preliminary space tests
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

def initialStep : Batch.Step R (correctedKernel D f hi R.action B) x y :=
  Batch.prepare R _ x y (matchSpans D f hi s hs B R b x y field a)
    (fun g => (preliminaryUnit D f hi s hs B R b x y field a g).getD 1)
    (unit_carries D f hi s hs B R b x y field a)

def batchSection : R.Corrections ⊤ (initialSpace D f hi B R x) where
  coeff g := if kernelCheck D f hi s hs B R.action b g.val then 1
    else (preliminaryUnit D f hi s hs B R b x x field a g.val).getD 1
  identity := ite_eq_left ((kernelCheck_iff D f hi s hs B R.action b _).mpr
    (Subgroup.one_mem _))
  carries g := by
    split
    · next hg =>
        have hm := (kernelCheck_iff D f hi s hs B R.action b _).mp hg
        rw [R.move_basic,R.orbitSpan_preserved _ x g.val hm]
    · exact unit_carries D f hi s hs B R b x x field a g.val g.property.2

theorem batchSection_kernel (g : R.batchGroup ⊤ (initialSpace D f hi B R x))
    (hg : g.val ∈ correctedKernel D f hi R.action B) :
    (batchSection D f hi s hs B R b x field a).coeff g = 1 :=
  ite_eq_left ((kernelCheck_iff D f hi s hs B R.action b _).mpr hg)

end Chart

end Mixed
end GI.LogSquared.Positions
end

