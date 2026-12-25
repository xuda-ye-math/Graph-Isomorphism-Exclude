module

public import GIReduce.Position.Batches.Mixed.Local

@[expose] public section

/-!
# Request counts for local positions

The number of recursive nodes has exponent O(s + t²). The entire
request count, including all nonrecursive intersections and linear
restorations, has exponent O(s + t³). Substituting the fixed local
parameter t gives the bound in terms of the original s and ℓ.
-/

noncomputable section
namespace GI.Position.Batches.Mixed

open Module BudgetTest Pick Primitive

def localExp (t : ℕ) := exponent t (t^2) (10*t^2) (localConstant*t^2)
def localWork (t s : ℕ) := workExponent t (t^2) (10*t^2) (localConstant*t^2) s
def localScale := localConstant+33

theorem local_exp {t : ℕ} (ht : 0 < t) : localExp t ≤ localScale*t^2 := by
  unfold localExp exponent localScale
  have h : t ≤ t^2 := Nat.le_self_pow (by decide) _
  nlinarith

theorem local_exp_depth (s : ℕ) {t : ℕ} (ht : 0 < t) :
    localExp t * roundUp s (t^2) ≤ localScale*(s+t^2) := by
  refine (Nat.mul_le_mul_right _ (local_exp ht)).trans ?_
  rw [mul_assoc,mul_comm (t^2)]
  exact Nat.mul_le_mul_left _ (roundUp_bounds s (Nat.pow_pos ht)).2

theorem local_total (s : ℕ) {t : ℕ} (ht : 0 < t) :
    localExp t * roundUp s (t^2) + localWork t s ≤
      (2*localScale+245)*(s+t^3) := by
  have h₁ : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
  have h₂ := Nat.mul_le_mul_left localScale h₁
  have h₃ : 1 ≤ t^3 := Nat.pow_pos ht
  change localExp t * _ + (localExp t + 2*t*(t^2+t)+245*s+10) ≤ _
  nlinarith only [h₁,h₂,h₃,local_exp ht,local_exp_depth s ht,Nat.zero_le (localScale*s)]

theorem local_cube (s : ℕ) {ℓ : ℕ} (hl : 0 < ℓ) :
    s + (ℓ+height s)^3 ≤ 4097*(s+ℓ^3) := by
  have h : (height s)^3 ≤ 512*(s+ℓ^3) := by
    by_cases hs : s = 0
    · have h₁ : 1 ≤ ℓ^3 := Nat.pow_pos hl
      rw [hs,show height 0 = 1 by decide]
      omega
    · exact (height_power (Nat.pos_of_ne_zero hs) 3).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rcases le_total ℓ (height s) with h₁|h₁
  · have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ (height s)) 3
    rw [← two_mul,mul_pow] at h₂
    omega
  · have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_left h₁ ℓ) 3
    rw [← two_mul,mul_pow] at h₂
    omega

namespace Recipe

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t s ℓ : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) (z : BoundedNode.{u} G ι P F t)

theorem local_nodes (hz : Good s z) :
    locations.nodes ops e ht z ≤ 2^(localScale*(s+t^2)) := by
  have hs := hz.1.trans (roundUp_bounds s (show 0 < t^2 from Nat.pow_pos ht)).1
  rw [mul_comm] at hs
  exact (locations.node_exponent ops e ht z (local_profile ht) (inherit_good ops e ht)
    hz _ hs).trans (Nat.pow_le_pow_right (by decide) (local_exp_depth s ht))

theorem local_work (hz : Good s z) :
    locations.total ops e ht (locations.work ops e ht) z ≤
      2^((2*localScale+245)*(s+t^3)) := by
  have hs := hz.1.trans (roundUp_bounds s (show 0 < t^2 from Nat.pow_pos ht)).1
  rw [mul_comm] at hs
  exact (locations.total_work ops e ht z (local_profile ht) (inherit_good ops e ht)
    (fun _ h => h.1) hz _ hs).trans (Nat.pow_le_pow_right (by decide) (local_total s ht))

theorem local_requests (hg : SimpleBound ℓ (z.val.A.outer z.val.η).range)
    (hl : 0 < ℓ) (hs : z.val.degree ≤ s) (he : t = ℓ + height s) :
    locations.total ops e ht (locations.work ops e ht) z ≤
      2^(((2*localScale+245)*4097)*(s+ℓ^3)) := by
  have hh : Good s z := ⟨hs,fun T _ _ h hn => (hg T h hn).trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine (local_work ops e ht z hh).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [he,mul_assoc (2*localScale+245) 4097]
  exact Nat.mul_le_mul_left _ (local_cube s hl)

end Recipe
end GI.Position.Batches.Mixed
