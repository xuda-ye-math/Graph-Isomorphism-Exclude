module

public import GIReduce.Bound.LogSquared.Chief.Rate

@[expose] public section

/-!
# Descending the entire chief series on a fixed packed cover

No output of a comparison becomes the next size bound. Every
probe and every level receives a local reserve. The reserve at
the full denominator includes the final projection and cleanup.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated
variable {l r : ℕ}

variable (S : Access d j k l a b) (h : SmallIndex j N t) (he : t.J.cyclicLifts = [])
    (hb : t.J.cover.denominator ≤ B.group) (e : ℕ)

def walk : {B : Slice t.J} → t.J.cover.denominator ≤ B.group →
    Chain (Listed.limit d N k) B → t.AtSlice B
  | _, _, .done B ht => charge (entry t B ht) (LogSquaredBudget e e N d)
  | _, hb, .step _ z m next =>
    charge (Chief.step S h he hb z.strict.le m (walk (hb.trans z.strict.le) next))
      ((z.visits + 1) * LogSquaredBudget e e N d)

variable (P : Chain (Listed.limit d N k) B)

theorem walk_length {x} (hx : (walk S h he e hb P).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  cases P with
  | done B ht => exact entry_length ht hx
  | step B z m next =>
    exact step_length S h he hb z.strict.le m (walk S h he e (hb.trans z.strict.le) next) hx

include h in
theorem levels : t.J.degree^2 + 1 ≤ LogSquaredBudget 0 3 N d := by
  have hd : t.J.degree ≤ LogSquaredBudget 0 1 N d := by
    have := t.degree_le.trans h.1
    simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul,pow_one]
    omega
  exact sum (power hd 2) (show 1 ≤ LogSquaredBudget 0 0 N d from
    LogSquaredBudget.positive _ _ _ _)

def levelA (k c a e : ℕ) := stepA k c a + e
def levelB (k c b e : ℕ) := stepB k c b + (3+e) + 1

theorem walk_cost (hq : t.q = 1) :
    (walk S h he e hb P).data.visits ≤ P.levels *
      LogSquaredBudget (levelA k S.block.fee a e) (levelB k S.block.fee b e) N d := by
  induction P with
  | done B ht =>
    rw [walk,Chain.levels,one_mul]
    have hv := entry_visits (t := t) ht
    rw [hq] at hv
    have hs := sum (hv.trans (LogSquaredBudget.constant 64 N d))
      (le_refl (LogSquaredBudget e e N d))
    exact hs.trans (raise (by unfold levelA; omega) (by unfold levelB stepB; omega))
  | step B z m next ih =>
    rw [walk,Chain.levels,Nat.succ_mul next.levels]
    simp only [Inflated.charge]
    have hz : z.visits+1 ≤ LogSquaredBudget 0 3 N d :=
      (Nat.succ_le_succ ((Nat.le_add_right z.visits _).trans
        (z.bound.trans (Slice.full t.J).rank_bound))).trans (levels h)
    have hu := product hz (le_refl (LogSquaredBudget e e N d))
    rw [Nat.zero_add] at hu
    refine (Nat.add_le_add (cost S h he hb z.strict.le m _ hq) le_rfl).trans ?_
    rw [Nat.add_assoc]
    exact Nat.add_le_add (ih _) (sum le_rfl hu)

end GI.LogSquared.Chief
