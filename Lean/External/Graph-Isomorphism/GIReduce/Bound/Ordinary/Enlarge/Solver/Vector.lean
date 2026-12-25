module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Groups
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Count

@[expose] public section

/-!
# Local allowance at a vector node

An arbitrary list of preliminary attachments with total mass
at most that of the vector node is permitted. In applications
this list is empty or a singleton. Only their aggregate is
used. A split may omit children of zero mass.
-/

namespace GI.Tasks.Branch

universe u v w

variable (B : Branch.{u,v,w}) (x : B.Node)


theorem terminal : B.Allowance x [] := by
  unfold Allowance
  simp only [List.map_nil,List.sum_nil]
  split <;> positivity

theorem single (hn : (B.label x).kind ≠ .vector)
    (q : B.Child x) (hm : B.mass (B.next x q) ≤ GI.CFSG.Scale.ledger * B.mass x) :
    B.Allowance x [q] := by
  rw [Allowance,ite_eq_right hn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  apply (pow_le_pow_left₀ (zero_le_one.trans (B.positive _)) hm 4).trans
  rw [mul_pow]
  have hc : GI.CFSG.Scale.ledger^4 ≤ 2^GI.CFSG.Scale.branchBits :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_eq GI.CFSG.Scale.ledger_fourth
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable (r v : List (B.Child x))

theorem attachment (hr : ∀ q ∈ r, (B.label (B.next x q)).kind = .preliminary)
    (hm : (r.map (fun q => B.mass (B.next x q))).sum ≤ B.mass x) :
    (r.map (fun q => B.weight (B.next x q))).sum ≤ B.mass x ^ 4 := by
  have he : r.map (fun q => B.weight (B.next x q)) =
      r.map (fun q => B.mass (B.next x q)^4) := by
    apply List.map_congr_left
    intro q hq
    simp only [weight,hr q hq,reduceCtorEq,↓reduceIte]
  rw [he]
  have hp : 0 ≤ (r.map (fun q => B.mass (B.next x q))).sum := by
    rw [sum_get]
    exact Finset.sum_nonneg fun i _ => zero_le_one.trans (B.positive _)
  exact (fourth_sum r _ (fun _ _ => zero_le_one.trans (B.positive _))).trans
    (pow_le_pow_left₀ hp hm _)

theorem split_bound {b : ℕ} (hb : 2 ≤ b) (hl : v.length ≤ b^2)
    (hv : ∀ q ∈ v, (b:ℝ) * B.mass (B.next x q) ≤ B.mass x) :
    (v.map (fun q => B.weight (B.next x q))).sum ≤ B.mass x ^ 4 := by
  have hh := sum_scaled (a := 1) (b := 4) (g := fun q => B.weight (B.next x q))
    (h := fun q => B.mass (B.next x q)^4) v
    (fun _ => by rw [one_mul]; exact (B.weight_bounds _).2)
  rw [one_mul] at hh
  exact hh.trans (fourth_split v _ hb hl fun q hq =>
    ⟨zero_le_one.trans (B.positive _),hv q hq⟩)

theorem vector (hx : (B.label x).kind = .vector)
    (hr : ∀ q ∈ r, (B.label (B.next x q)).kind = .preliminary)
    (hm : (r.map (fun q => B.mass (B.next x q))).sum ≤ B.mass x)
    {b : ℕ} (hb : 2 ≤ b) (hl : v.length ≤ b^2)
    (hv : ∀ q ∈ v, (b:ℝ) * B.mass (B.next x q) ≤ B.mass x) :
    B.Allowance x (r ++ v) := by
  rw [Allowance,ite_eq_left hx,List.map_append,List.sum_append]
  apply (add_le_add (B.attachment x r hr hm) (B.split_bound x v hb hl hv)).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end GI.Tasks.Branch
