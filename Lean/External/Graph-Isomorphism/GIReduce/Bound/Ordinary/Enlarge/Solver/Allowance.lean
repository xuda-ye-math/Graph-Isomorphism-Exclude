module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Branch
public import GITheory.Bound.Tasks.FourthPower
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

/-!
# A local fourth-power allowance for mixed recursion

Use coefficient four at a vector task. An attached preliminary
intersection costs one unit. A split of the vector task into
at most b² children of relative mass at most 1/b costs one more
unit. Both are affordable even if the primary rank is unchanged.
-/

namespace GI.Tasks.Branch

universe u v w

variable (B : Branch.{u,v,w}) (x : B.Node)


noncomputable def weight : ℝ :=
  if (B.label x).kind = .vector then 4 * B.mass x ^ 4 else B.mass x ^ 4

noncomputable def credit : ℝ := (2^GI.CFSG.Scale.creditBits)^((B.label x).rank) * B.weight x

def Allowance (l : List (B.Child x)) : Prop :=
  if (B.label x).kind = .vector then
    (l.map (fun q => B.weight (B.next x q))).sum ≤ 3 * B.mass x ^ 4
  else
    (l.map (fun q => B.mass (B.next x q) ^ 4)).sum ≤ 2^GI.CFSG.Scale.branchBits * B.mass x ^ 4

theorem fourth_pos : 1 ≤ B.mass x ^ 4 := one_le_pow₀ (B.positive x)

theorem weight_bounds : B.mass x ^ 4 ≤ B.weight x ∧ B.weight x ≤ 4 * B.mass x ^ 4 := by
  have hm : B.mass x ^ 4 ≤ 4 * B.mass x ^ 4 :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  unfold weight
  split <;> exact ⟨by first | exact hm | exact le_rfl,by first | exact hm | exact le_rfl⟩

theorem weight_pos : 1 ≤ B.weight x := (B.fourth_pos x).trans (B.weight_bounds x).1

theorem credit_pos : 1 ≤ B.credit x :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) (B.weight_pos x)

theorem weak_step (q : B.Child x) :
    (B.label (B.next x q)).rank ≤ (B.label x).rank :=
  (Nat.le_add_right _ _).trans (Label.step_rank (B.step x q))

theorem strict_step (hn : (B.label x).kind ≠ .vector) (q : B.Child x) :
    (B.label (B.next x q)).rank < (B.label x).rank :=
  Label.next_rank hn (.first (B.step x q))

theorem credit_mono {n : ℕ} (h : (B.label x).rank ≤ n) :
    B.credit x ≤ (2^GI.CFSG.Scale.creditBits)^n * B.weight x :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h)
    (zero_le_one.trans (B.weight_pos x))

theorem vector_child (q : B.Child x) :
    B.credit (B.next x q) ≤ (2^GI.CFSG.Scale.creditBits)^(B.label x).rank * B.weight (B.next x q) :=
  B.credit_mono _ (B.weak_step x q)

theorem ordinary_child (hn : (B.label x).kind ≠ .vector) (q : B.Child x) :
    (2^GI.CFSG.Scale.creditBits) * B.credit (B.next x q) ≤
      ((2^GI.CFSG.Scale.creditBits)^(B.label x).rank * 4) * B.mass (B.next x q)^4 := by
  rw [credit,← mul_assoc,← pow_succ',mul_assoc _ 4]
  exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (B.strict_step x hn q))
    (B.weight_bounds _).2 (zero_le_one.trans (B.weight_pos _)) (by positivity)

end GI.Tasks.Branch
