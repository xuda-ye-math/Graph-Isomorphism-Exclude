module

public import GIReduce.LogSquared.Positions.TreePairReply
public import GIReduce.LogSquared.Positions.TreeRowSchedule

@[expose] public section

/-!
# Short transversals for the restriction of the initial kernel to the common group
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
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)
variable (q : Success R (initialKernel D f hi B R) x y)

open Blocks.Sections
attribute [local instance] indexEq

abbrev silent := (initialKernel D f hi B R).subgroupOf (commonGroup D f hi B R x)

omit [Fintype ι] [DecidableEq S] [DecidableEq F] in
theorem silent_index : (silent D f hi B R x).index ≤ batchCap D B := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  have hs : initialKernel D f hi B R ≤ commonGroup D f hi B R x :=
    Batch.included R _ x
  have hb : (initialKernel D f hi B R).index ≤ batchCap D B := by
    rw [Subgroup.index_eq_card]
    exact (label_bounds D f hi R.action B).1
  exact (Nat.le_mul_of_pos_right _ (commonGroup D f hi B R x).index_pos).trans
    ((Subgroup.relIndex_mul_index hs).le.trans hb)

def silentGens := liftList (commonGroup D f hi B R x)
  (kernelGenerators D f hi s hs B R.action b)
  ((kernel_output D f hi s hs B R.action b).1.generated.le.trans (Batch.included R _ x))

theorem silentGens_eq : listGroup (silentGens D f hi s hs B R b x) = silent D f hi B R x := by
  rw [silentGens,liftList_eq,(kernel_output D f hi s hs B R.action b).1.generated]

def silentTails := tails (silent D f hi B R x) _
  (memberAt_iff _ (labelDomain D f hi) _ (kernel_output D f hi s hs B R.action b).1.generated
    (commonGroup D f hi B R x)) q.gens (batchCap D B)

theorem silentTails_spec :
    (silentTails D f hi s hs B R b x y q).length ≤ batchCap D B ∧
      Covers (silent D f hi B R x) (silentTails D f hi s hs B R b x y q) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  exact tails_spec _ _ _ _ _ q.top (silent_index D f hi B R x)

end Chart

end Mixed
end GI.LogSquared.Positions
end

