module

public import GIReduce.LogSquared.Coordinates.Aligned

@[expose] public section

/-!
# Polynomial charges in the original dimensions
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

open GI.Vector.Affine.Frame

structure SlotData (D : Decomposition ρ) where
  rows : ∀ x, Option (LineTable E (Fourth E (D.V x)))
  arrows : ∀ g x, Aligned (D.motion.lift g x) (rows (D.motion.π g x)) (rows x)

namespace SlotData
variable (P : SlotData D) [DecidableEq E] (S : D.fourth.Scheme) (hd : 0 < finrank E V)

def refinement : Refinement D.fourth where
  tables := P.rows
  compatible g x := by
    change D.X at x
    exact (P.arrows g x).follows

include hd in
theorem product :
    (∏ x, Fintype.card (P.refinement.extra x).I) ≤ (finrank E V)^widthPower := by
  rw [D.dimensions,← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro x _
  change D.X at x
  have _ := Refinement.slot_nontrivial hd D x
  exact (P.arrows 1 x).width (finrank_pos_iff.mpr inferInstance)

omit [DecidableEq E] in
include hd in
theorem positive : 0 < finrank E (Fourth E V) := by
  rw [FourthPower.dimension]
  exact pow_pos hd _

abbrev result := (P.refinement.scheme S (positive hd)).family

include hd in
theorem estimate [Module.Finite E V] (hs : D.Small S) :
    let A := P.result S hd
    Fintype.card A.I ≤ (finrank E V) ^ (132+widthPower) ∧
    (∑ i, finrank E (A.W i)) ≤ (finrank E V) ^ (132+widthPower+4) ∧
    Fintype.card (A.I × A.I) ≤ (finrank E V) ^ ((132+widthPower)*2) :=
  P.refinement.bounds S (positive hd) (D.power_count S hs) (P.product hd)
    (FourthPower.dimension E V).le

end SlotData
end

end GI.LogSquared.Coordinates

