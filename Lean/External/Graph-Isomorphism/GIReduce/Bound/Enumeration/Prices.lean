module

public import GIReduce.Bound.Pass.Requests
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# Composing adaptive queries at the enumeration bound

Use the smaller scale for both request magnitudes, and the enumeration
scale for local work. Closing a query sums over actual occurrences, so
repeated questions are included even when their answers coincide.
-/

namespace GI.Enumeration

open GI.Bound

universe u v w u' v'

def limits (p : Prices) (d N : ℕ) : Query.Limits :=
  ⟨p.work.eval (workScale d) N, p.calls.eval (requestScale d) N,
    p.bits.eval (requestScale d) N⟩

variable {d N M : ℕ}

theorem as_work (p : Monomial) (hd : 5 ≤ d) (N : ℕ) :
    p.eval (requestScale d) N ≤ p.asWork.eval (workScale d) N := by
  have hu : requestScale d ≤ workScale d ^ 64 :=
    (request_le_work hd).trans (Nat.le_self_pow (by decide) _)
  rw [Monomial.eval, Monomial.asWork, Monomial.eval, Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)

theorem combined_work (p q : Prices) (hd : 5 ≤ d) (hn : 2 ≤ N) :
    p.work.eval (workScale d) N +
        p.calls.eval (requestScale d) N * q.work.eval (workScale d)
          (p.bits.eval (requestScale d) N) ≤
      (p.thenRun q).work.eval (workScale d) N := by
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  rw [Monomial.product_eval, Monomial.substitute_eval]
  exact Nat.add_le_add le_rfl
    (Nat.mul_le_mul (as_work _ hd _) (q.work.mono_size _ (as_work _ hd _)))

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
    {R : Type u'} {Response : R → Type v'} {p q : Prices}
    {f : ∀ x, Reply x} {bits : Q → ℕ} {rbits : R → ℕ} {program : Query Reply α}
    {resolve : ∀ x, Query Response (Reply x)} {service : ∀ r, Response r}

/-- The original parameter and packet estimates are unchanged. -/
theorem within_old (hd : 5 ≤ d)
    (h : Query.Within bits f program (p.limits (Scales.mk d) N)) :
    Query.Within bits f program (limits p d N) :=
  ⟨h.1.trans (p.work.monotone (old_work_le hd) le_rfl), h.2⟩

theorem within_mono (h : Query.Within bits f program (limits p d M)) (hm : M ≤ N) :
    Query.Within bits f program (limits p d N) :=
  ⟨h.1.trans (p.work.mono_size _ hm), h.2.1.trans (p.calls.mono_size _ hm),
    fun x hx => (h.2.2 x hx).trans (p.bits.mono_size _ hm)⟩

theorem within_substitute (hd : 5 ≤ d) (hn : 2 ≤ N)
    (ho : Query.Within bits (Query.induced resolve service) program (limits p d N))
    (hi : ∀ x, bits x ≤ p.bits.eval (requestScale d) N →
      Query.Within rbits service (resolve x) (limits q d (bits x))) :
    Query.Within rbits service (program.substitute resolve) (limits (p.thenRun q) d N) := by
  have he := Query.Within.substitute ho
    (inner := limits q d (p.bits.eval (requestScale d) N))
    (fun x hx => within_mono (hi x hx) hx)
  refine ⟨he.1.trans (combined_work p q hd hn), he.2.1.trans ?_,
    fun y hy => (he.2.2 y hy).trans ?_⟩
  · simp only [Query.Limits.thenRun, limits, Prices.thenRun, Monomial.product_eval,
      Monomial.substitute_eval, le_refl]
  · simp only [Query.Limits.thenRun, limits, Prices.thenRun, Monomial.substitute_eval, le_refl]

/-- Each request is charged at its actual input size, including repeated
occurrences. No validity premise is needed for the supplied reply function. -/
theorem total_work (hd : 5 ≤ d) (hn : 2 ≤ N) (h : Query.Within bits f program (limits p d N))
    (cost : Q → ℕ) (unit : Monomial)
    (bound : ∀ x, bits x ≤ p.bits.eval (requestScale d) N →
      cost x ≤ unit.eval (workScale d) (bits x)) :
    program.totalCost f cost ≤
      (p.work.plus (p.calls.asWork.product (unit.substitute p.bits.asWork))).eval (workScale d) N := by
  let inner : Prices := ⟨unit, ⟨0, 0⟩, ⟨0, 0⟩⟩
  apply le_trans _ (combined_work p inner hd hn)
  exact Query.Within.totalCost h cost _ fun x hx =>
    (bound x hx).trans (unit.mono_size _ hx)

end GI.Enumeration
