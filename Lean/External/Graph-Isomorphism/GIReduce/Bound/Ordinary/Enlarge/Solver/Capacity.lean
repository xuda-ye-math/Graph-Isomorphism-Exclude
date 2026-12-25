module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Allowance

@[expose] public section

/-!
# The mixed allowance pays for one visit and all its descendants

The strict and weak cases share a single credit function. In the
strict case even a nonempty list with just one child lowers the rank
and can pay the unit of local overhead. Empty lists need no drop.
-/

namespace GI.Tasks.Branch

universe u v w

variable (B : Branch.{u,v,w}) (x : B.Node)


theorem sum_scaled {I : Type v} {g h : I → ℝ} {a b : ℝ} (l : List I)
    (hi : ∀ i, a * g i ≤ b * h i) : a * (l.map g).sum ≤ b * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,mul_add]
    exact add_le_add (hi i) ih

variable (l : List (B.Child x)) (h : B.Allowance x l)

include h

theorem vector_capacity (hv : (B.label x).kind = .vector) :
    1 + (l.map (fun q => B.credit (B.next x q))).sum ≤ B.credit x := by
  rw [Allowance,ite_eq_left hv] at h
  have hh := sum_scaled (a := 1) (b := ((2:ℝ)^GI.CFSG.Scale.creditBits)^(B.label x).rank)
    (g := fun q => B.credit (B.next x q)) (h := fun q => B.weight (B.next x q))
    l (fun q => by rw [one_mul]; exact B.vector_child x q)
  rw [one_mul] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have ht : 1 ≤ ((2:ℝ)^GI.CFSG.Scale.creditBits)^(B.label x).rank * B.mass x ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) (B.fourth_pos x)
  rw [credit,weight,ite_eq_left hv]
  linarith only [ht,hu]

theorem ordinary_capacity (hn : (B.label x).kind ≠ .vector) :
    1 + (l.map (fun q => B.credit (B.next x q))).sum ≤ B.credit x := by
  rw [Allowance,ite_eq_right hn] at h
  rcases l with _ | ⟨q,l⟩
  · simpa using B.credit_pos x
  have hp : 1 ≤ (B.label x).rank := (Nat.succ_le_succ (Nat.zero_le _)).trans
    (B.strict_step x hn q)
  have hh := sum_scaled (q :: l) (B.ordinary_child x hn)
  have hu := hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have ht : 2 ≤ ((2:ℝ)^GI.CFSG.Scale.creditBits)^(B.label x).rank * B.mass x ^ 4 := by
    have hc : (2:ℝ) ≤ 2^GI.CFSG.Scale.creditBits := by
      have hp' : 1 ≤ GI.CFSG.Scale.creditBits := by unfold GI.CFSG.Scale.creditBits; omega
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp'
    exact (hc.trans (pow_one _).ge).trans
      ((pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hp).trans
        (le_mul_of_one_le_right (by positivity) (B.fourth_pos x)))
  rw [credit,weight,ite_eq_right hn]
  have he : (8:ℝ) * 2^GI.CFSG.Scale.branchBits = 2^GI.CFSG.Scale.creditBits := by
    exact_mod_cast GI.CFSG.Scale.branch_credit
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^GI.CFSG.Scale.creditBits)
  rw [← he] at hu ht
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  have hz := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^GI.CFSG.Scale.branchBits)
  linarith only [hu,hz]

theorem capacity :
    1 + (l.map (fun q => B.credit (B.next x q))).sum ≤ B.credit x := by
  by_cases hv : (B.label x).kind = .vector
  · exact B.vector_capacity x l h hv
  · exact B.ordinary_capacity x l h hv

end GI.Tasks.Branch
