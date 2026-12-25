module

public import GIReduce.Bound.LogSquared.Chief.Step

@[expose] public section

/-!
# A common rate for the four layer comparisons

The two branching comparisons have spread at most 64 after packing.
The direct computation on the perfect layer is charged at the degree
of its compact action. Preparations are accounted for in the walk.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated
variable {l r : ℕ}

theorem raise {u v : ℕ} (h : a ≤ u) (g : b ≤ v) :
    LogSquaredBudget a b N d ≤ LogSquaredBudget u v N d :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h))
    (Nat.pow_le_pow_right (by omega) g)

def stepA (k c a : ℕ) := a + fee k c
def stepB (k c b : ℕ) := 64 + (1 + (6*864 + b) + 1) + 128 * fee k c

variable (S : Access d j k l a b) (h : SmallIndex j N t) (he : t.J.cyclicLifts = [])
    (hb : t.J.cover.denominator ≤ B.group) (hu : B.group ≤ U.group)
    (m : Mode (Listed.limit d N k) B U) (z : t.AtSlice U)

include h in
theorem solvable : t.affineRate ≤ LogSquaredBudget 0 (6*864) N d := by
  rw [TopQuestion.affineRate,TopQuestion.affineInput,← pow_mul]
  exact (Nat.pow_le_pow_left (h.1.trans (Nat.le_add_right N 2)) _).trans (Exact.ordinary _ _ _)

theorem cost (hq : t.q = 1) :
    (step S h he hb hu m z).data.visits ≤ z.data.visits +
      LogSquaredBudget (stepA k S.block.fee a) (stepB k S.block.fee b) N d := by
  unfold stepA stepB
  cases m with
  | basic m =>
    cases m with
    | listed =>
      refine (TopQuestion.AtSlice.step_visits B hu z).trans (Nat.add_le_add_left ?_ _)
      rw [hq]
      exact (LogSquaredBudget.constant 64 N d).trans (raise (by omega) (by omega))
    | linear hs v =>
      exact (single_cost hu z (t.leaves B U hs v) hq (solvable h)).trans
        (Nat.add_le_add_left (raise (by omega) (by omega)) _)
  | vector v _ _ =>
    exact (single_cost hu z (Chief.leaves h he hb S.affine S.priced) hq
      (le_refl (LogSquaredBudget a b N d))).trans
      (Nat.add_le_add_left (raise (by omega) (by omega)) _)
  | chief w _ =>
    let D := S.action.build h he w
    exact (compare_cost S.block D.val z hq D.property).trans
      (Nat.add_le_add_left (raise (by omega) (by omega)) _)

end GI.LogSquared.Chief
