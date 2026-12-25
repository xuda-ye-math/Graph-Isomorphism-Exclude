module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Cursor

@[expose] public section

/-!
# Exits from the upward scan

The small root uses the original child rows. Elsewhere failure must
refer to the exact relaxation that the running scan tested. In both
cases the map to parent rows is the same coset projection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.RAM.Quartic.Aligned.Common

open GI.Auxiliary.SingleExponential.Components.Synchronization


namespace Cursor

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    {q : Comparison p G X W} {A : Demand q.P q.R q.x.val q.y.val d} {hs : 1 ≤ Fintype.card X}
    (z : Cursor q A hs)

def Small : Prop :=
  z.pos.r = 0 ∧ (centerStab A).index < 2 ^ (largeLevelC * Fintype.card X)

theorem threshold (h : ¬ z.Small) : minLarge A (Fintype.card X) largeLevelC ≤ z.pos.r := by
  unfold minLarge
  split
  · rename_i lt
    exact Nat.pos_of_ne_zero fun he => h ⟨he, lt⟩
  · exact Nat.zero_le _

theorem small_width (h : z.Small) :
    z.pos.E.J.relIndex z.node.H ≤
      max 1 (Fintype.card X ^ 2) * 2 ^ (largeLevelC * Fintype.card X) := by
  have he : levelThreshold A (Fintype.card X) largeLevelC z.pos.r =
      2 ^ (largeLevelC * Fintype.card X) := by
    simp [levelThreshold, rootThreshold, h.1, h.2]
  exact z.pos.width.trans_eq (congrArg (_ * ·) he)

theorem large_width (h : ¬ z.Small) :
    z.pos.E.J.relIndex z.node.H ≤
      max 1 (Fintype.card X ^ 2) * 2 ^ (8 * Fintype.card X) :=
  z.pos.width.trans_eq (congrArg (_ * ·) (levelThreshold_large A largeLevelC (z.threshold h)))

theorem big (h : ¬ z.Small) : 2 ^ (largeLevelC * Fintype.card X) ≤ z.node.deck.size := by
  rw [z.node.deck_size]
  exact treeState_large_index A q.gens q.top q.u q.faithful largeLevelC (by decide)
    hs (z.threshold h) z.pos.hr

theorem pow7 : z.node.deck.size ^ 7 ≤ A.n ^ 8 := by
  rw [z.node.deck_size]
  exact z.node.H_index_pow7

variable [DecidableEq G]

def smallRoot (h : z.Small) : SmallRoot A (Fintype.card X) largeLevelC where
  deck := z.node.deck
  unit := z.node.deck_unitBase
  root := z.root_of_zero h.1
  small := by
    have hr : z.node.H = centerStab A := z.root_of_zero h.1
    rw [z.node.deck_size, hr]
    exact h.2
  child := z.below.child
  lin := z.below.lin
  size := z.below.size
  proj := z.below.proj
  proj_eq := z.below.proj_eq
  proj_center := z.below.proj_center
  level := z.below.level z.node.hH_le
  mem _ _ := Iff.rfl
  k := z.below.k
  card := z.below.card
  width := z.small_width h

def failure (h : ¬ z.Small) (hn : ¬ z.Passes) :
    ThinFailure A q.gens (Fintype.card X) largeLevelC :=
  ThinFailure.ofBelow z.node.deck_unitBase z.node.hH_le z.below (z.rows.tests q)
    (z.large_width h) (z.big h) z.pow7
    (mt (z.rows.passes_iff q z.pos.unit z.node.deck_unitBase z.pos.smaller z.node.hH_le).mpr hn)

end Cursor

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
