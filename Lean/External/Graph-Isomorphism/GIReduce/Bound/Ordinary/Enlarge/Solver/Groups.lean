module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Fourth

@[expose] public section

/-!
# Combining the ordinary and equation ledgers

Each visit may expand to an adaptive list of recursive requests.
A direct child spends its ordinary entry. The affine coefficient allows
two fourth powers of twice the charge, including optional rounding
of each logarithmic weight. Nothing is charged for a
terminal call absorbed by the local procedure.
-/

namespace GI.Tasks.Branch

universe u v w i

variable {I : Type i} {J : Type v} (l : List I) (children : I → List J)
    (f : J → ℝ) (a e : I → ℕ)

private theorem flattened
    (hf : ∀ i ∈ l, ((children i).map f).sum ≤ (a i:ℝ)^4 + 32 * (e i:ℝ)^4) :
    ((l.flatMap children).map f).sum ≤
      (l.map (fun i => (a i:ℝ)^4)).sum + 32 * (l.map (fun i => (e i:ℝ)^4)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons,mul_add,add_add_add_comm]
    exact add_le_add (hf _ List.mem_cons_self)
      (ih fun j hj => hf _ (List.mem_cons_of_mem _ hj))

private theorem fourth_entry :
    (l.map (fun i => (a i:ℝ)^4)).sum ≤ ((l.map a).sum:ℝ)^4 := by
  have h := fourth_sum l (fun i => (a i:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  rw [Nat.cast_list_sum,List.map_map]
  exact h

theorem grouped_fourth {m : ℝ}
    (hf : ∀ i ∈ l, ((children i).map f).sum ≤ (a i:ℝ)^4 + 32 * (e i:ℝ)^4)
    (ha : ((l.map a).sum:ℝ) ≤ GI.CFSG.Scale.ledger * m) (he : ((l.map e).sum:ℝ) ≤ 2048 * m) :
    ((l.flatMap children).map f).sum ≤ 2^GI.CFSG.Scale.branchBits * m^4 := by
  apply (flattened l children f a e hf).trans
  apply (add_le_add ((fourth_entry l a).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 4))
    (mul_le_mul_of_nonneg_left ((fourth_entry l e).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) he 4)) (by norm_num : (0:ℝ) ≤ 32))).trans
  rw [mul_pow,mul_pow 2048,← mul_assoc 32,← add_mul]
  have hc : GI.CFSG.Scale.ledger^4 + 32*2048^4 ≤ 2^GI.CFSG.Scale.branchBits := by
    rw [← GI.CFSG.Scale.ledger_fourth]
    have ht : 32*2048^4 ≤ GI.CFSG.Scale.ledger^4 :=
      (by decide : 32*2048^4 ≤ (2^48)^4).trans (Nat.pow_le_pow_left GI.CFSG.Scale.ledger_ge 4)
    apply (Nat.add_le_add_left ht _).trans
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable (B : Branch.{u,v,w}) (x : B.Node)

theorem grouped (q : I → List (B.Child x))
    (hn : (B.label x).kind ≠ .vector)
    (hf : ∀ i ∈ l, ((q i).map (fun j => B.mass (B.next x j)^4)).sum ≤
      (a i:ℝ)^4 + 32 * (e i:ℝ)^4)
    (ha : ((l.map a).sum:ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x) (he : ((l.map e).sum:ℝ) ≤ 2048 * B.mass x) :
    B.Allowance x (l.flatMap q) := by
  rw [Allowance,ite_eq_right hn]
  exact grouped_fourth l q _ a e hf ha he

end GI.Tasks.Branch
