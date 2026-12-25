module

public import Isomorphism.Quartic.Graph.Payload
public import GIReduce.Graph.Compress
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compiling a priced paired calculation into a graph service

The simulation accounts for the entire word, the degree register and
the work of the calculation. It must return the compressed list on
the actual machine and restore the caller's other registers and memory.
-/

namespace GI.QuarticBudget

theorem dominates {C a b n d q : ℕ} (hq : q ≤ QuarticBudget C a b n d) :
    n + 2 + d + q ≤ QuarticBudget (C + 2) (a + 1) (b + 1) n d := by
  let z := 2 ^ ((a + 1) * d ^ 4)
  let x := (n + 2) ^ (b + 1)
  have hd : d ≤ (a + 1) * d ^ 4 :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) d).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hdz : d ≤ z := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hd)
  have hnx : n + 2 ≤ x := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn : n + 2 ≤ z * x := hnx.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hd' : d ≤ z * x := hdz.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hq' : q ≤ C * (z * x) := by
    rw [QuarticBudget, Nat.mul_assoc] at hq
    exact hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
  rw [QuarticBudget, Nat.mul_assoc, Nat.add_mul]
  change _ ≤ C * (z * x) + 2 * (z * x)
  omega

theorem overhead {C a b n d q : ℕ} (A k : ℕ) (hq : q ≤ QuarticBudget C a b n d) :
    A * (n + 2 + d + q) ^ k ≤
      QuarticBudget (A * (C + 2) ^ k) ((a + 1) * k) ((b + 1) * k) n d := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dominates hq) k)).trans ?_
  rw [QuarticBudget, QuarticBudget, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show (a + 1) * d ^ 4 * k = (a + 1) * k * d ^ 4 by ring]
  exact le_of_eq (by ring)

end GI.QuarticBudget

namespace GI.Quartic.PayloadImplementation

open GI.Graph GI.RAM

/-- A raw solution may contain redundant generators. The simulator includes
the compression pass, whose exactness and list length are proved here. -/
def of_simulation {ctx : Interface} (program : Program) (A k C a b : ℕ)
    (raw : ∀ d, 5 ≤ d → ∀ w : Payload, GammaHat d (listGroup w.body.1) → w.Items × ℕ)
    (correct : ∀ d hd w h, w.FaithfulFirst → listGroup (raw d hd w h).1 = w.answer)
    (price : ∀ d hd w h, w.FaithfulFirst →
      (raw d hd w h).2 ≤ QuarticBudget C a b w.encode.length d)
    (simulate : ∀ d hd w h, w.FaithfulFirst → ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
      RunsTo program s (s.set ctx.slot (w.output (w.compress (raw d hd w h).1)))
        (A * (w.encode.length + 2 + d + (raw d hd w h).2) ^ k)) :
    PayloadImplementation ctx where
  program := program
  C := A * (C + 2) ^ k
  a := (a + 1) * k
  b := (b + 1) * k
  execute := by
    intro d hd w h hf
    obtain ⟨he, hs⟩ := w.compress_answer hf _ (correct d hd w h hf)
    exact ⟨_, he, hs, fun s ready input =>
      (simulate d hd w h hf s ready input).mono
        (QuarticBudget.overhead A k (price d hd w h hf))⟩

end GI.Quartic.PayloadImplementation
