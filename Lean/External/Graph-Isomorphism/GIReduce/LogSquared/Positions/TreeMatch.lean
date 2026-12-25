module

public import GIReduce.LogSquared.Positions.TreeShift

@[expose] public section

/-!
# A complete short preliminary coset and its coefficient unit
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

abbrev initialSpace := R.orbitSpan (correctedKernel D f hi R.action B) x

def matchSpans : Stack.Reply
    (Batch.fiber R (initialSpace D f hi B R x) (initialSpace D f hi B R y)) :=
  let o := (kernel_output D f hi s hs B R.action b).1
  Batch.merge R _ _ _ _ _ (fun g => (preliminaryUnit D f hi s hs B R b x y field a g).isSome)
    (Batch.included R _ x) o.generated o.covers (preliminaryUnit_iff D f hi s hs B R b x y field a)
    (labelDomain D f hi)

theorem unit_carries (g : S) (hg : R.aligns (initialSpace D f hi B R x)
    (initialSpace D f hi B R y) g) :
    (initialSpace D f hi B R x).map
      (R.move g ((preliminaryUnit D f hi s hs B R b x y field a g).getD 1)).toLinearMap =
        initialSpace D f hi B R y := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
    ((preliminaryUnit_iff D f hi s hs B R b x y field a g).mpr hg)
  rw [hc,Option.getD_some]
  have he := R.correction_some field a b _ _ g (u := c) hc
  rw [(preliminaryRows_spec D f hi s hs B R b x).2.2,
    (preliminaryRows_spec D f hi s hs B R b y).2.2] at he
  exact he

omit [Fact p.Prime] [Algebra (ZMod p) F] in
theorem match_calls :
    (kernelTails D f hi s hs B R.action b).length + 1 ≤ batchCap D B + 1 :=
  Nat.succ_le_succ (kernel_output D f hi s hs B R.action b).2.1

end Chart

end Mixed
end GI.LogSquared.Positions
end

