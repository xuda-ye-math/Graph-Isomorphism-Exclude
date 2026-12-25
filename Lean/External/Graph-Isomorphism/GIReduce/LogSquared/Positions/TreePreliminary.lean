module

public import GIReduce.LogSquared.Positions.TreeTransversal

@[expose] public section

/-!
# Computing the two preliminary spans from the corrected kernel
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

def preliminaryRows := R.spanRows b (kernelGenerators D f hi s hs B R.action b) x

theorem preliminaryRows_spec :
    let l := preliminaryRows D f hi s hs B R b x
    l.length ≤ n ∧ LinearIndependent F l.get ∧
      rowSpan F l = R.orbitSpan (correctedKernel D f hi R.action B) x :=
  R.spanRows_correct b _ x (kernel_output D f hi s hs B R.action b).1.generated

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

def preliminaryUnit (g : S) :=
  R.correction field a b (preliminaryRows D f hi s hs B R b x)
    (preliminaryRows D f hi s hs B R b y) g

theorem preliminaryUnit_iff (g : S) :
    (preliminaryUnit D f hi s hs B R b x y field a g).isSome ↔
      R.aligns (R.orbitSpan (correctedKernel D f hi R.action B) x)
        (R.orbitSpan (correctedKernel D f hi R.action B) y) g := by
  rw [preliminaryUnit,Context.correction_iff,
    (preliminaryRows_spec D f hi s hs B R b x).2.2,
    (preliminaryRows_spec D f hi s hs B R b y).2.2]

end Chart

end Mixed
end GI.LogSquared.Positions
end

