module

public import Isomorphism.LogSquared.RowVisible
public import GIReduce.LogSquared.Coordinates.PreSourceScan
public import GIReduce.Bound.LogSquared.ScalarTable.Fixed

@[expose] public section

/-!
# Source and visibility for the internal homogeneous table

The source is needed only as a proposition. Its numerical bound
feeds the same scalar entry procedure as the external construction.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d s k r : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG)

omit [DecidableEq P] in
include main in
theorem source_slots (u : GI.LogSquared.Chief.FromCover N s) :
    slotProduct C ^ LocalBudget.exponent ≤ (s+N.dimension)^sourcePower := by
  obtain ⟨n,hn,H,⟨O⟩⟩ := u
  have hi := C.active_index O H.subtype H.subtype_injective main.factors
  rw [Nat.card_fin] at hi
  rw [sourcePower,pow_mul]
  have hn₂ : n ≤ s+N.dimension := hn.trans (Nat.le_add_right _ _)
  exact Nat.pow_le_pow_left (hi.trans (Nat.pow_le_pow_left hn₂ _)) _

variable [Nontrivial N.V] (c : CoverFacts) (A : Central.Pack N.initial Chief.tablePower r)
    (B : Cyclic.Block) (h : N.Envelope k s) (x : N.VectorPair) {b : ℕ}
    (L : MatchTable.Local (joined C c main) b)

theorem joint_visible :
    GI.Vector.Homogeneous.Terminal.Visible (ScalarTable.joint A)
      (MatchTable.input (joined C c main) x L) :=
  MatchTable.visible _ x L _ (by rw [ScalarTable.joint_kernel]; exact inf_le_left)
    (fun _ hg => invisible C c main hg)

def directTable := ScalarTable.internal A C h B (MatchTable.input (joined C c main) x L)
  (bounds C c main).1

theorem direct_good :
    x.Good (Frame.Coordinate.finish C.simple x (directTable C main c A B h x L).1) :=
  MatchTable.correct _ x L C.simple _
    (ScalarTable.internal_good A C h B _ _ (joint_visible C main c A x L))

theorem direct_fee : (directTable C main c A B h x L).2 ≤
    LogSquaredBudget (ScalarTable.feeA (ScalarTable.cap k (132+widthPower)) B.fee)
      (ScalarTable.feeB (ScalarTable.cap k (132+widthPower)) B.fee) s d :=
  ScalarTable.internal_cost A C h B _ _

end GI.LogSquared.Coordinates.Native
