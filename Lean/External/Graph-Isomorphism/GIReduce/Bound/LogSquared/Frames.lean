module

public import GIReduce.Bound.LogSquared.Order
public import GIReduce.Bound.LogSquared.Composition

@[expose] public section

/-!
# Short requests on the two concrete frames

Only reached requests are tested. Each short request already contains
its long packet estimate. The additional certificates concern the group
order, the action degree and the number of continuing questions.
-/

namespace GI.LogSquared.Exact
open GI.Faithful GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact (parameters perform wholeTop)

variable {d : ℕ} {c : Rules} {x : Faithful.Input d}

structure Priced (A : Ordinary.Exact.Solver c d) (a b m u : ℕ) : Prop where
  trace (j : Internal d) (hj : j.Compact) (F : Frame j) (he : F.Exact)
      (r : ∀ z : F.Request c, z.val.Reply) :
    (A.expand j F he).localCost r ≤ LogSquaredBudget a b j.measure d ∧
    ((A.expand j F he).requests r).length ≤ (d+2+j.degree)^m ∧
    ∀ z ∈ (A.expand j F he).requests r,
      Tight F c z.val ∧ d+2+z.val.sourceDegree ≤ (d+2+j.degree)^u

theorem anchor (t : Terminal x cutMonomial) :
    Nat.clog 2 t.promote.measure+1 ≤ Rules.logFactor.eval (d+2) (logSize x.degree+1) := by
  have h := (Nat.clog_mono_right 2 (anchor_le t (d+2))).trans
    (show Nat.clog 2 (Rules.anchor.eval (d+2) (x.degree+2)) ≤ logSize x.degree*5 by
      apply Nat.clog_le_of_le_pow
      rw [pow_mul,Rules.anchor,Monomial.eval,pow_zero,one_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  change _ ≤ (d+2)^6*(logSize x.degree+1)^1
  rw [pow_one]
  have h₁ : 5 ≤ (d+2)^6 := (by decide : 5 ≤ 2^6).trans (Nat.pow_le_pow_left (by omega) _)
  exact (by omega : Nat.clog 2 t.promote.measure+1 ≤ 5*(logSize x.degree+1)).trans
    (Nat.mul_le_mul_right _ h₁)

theorem order (t : Terminal x cutMonomial) (ht : Sharp t) (hs : 1 ≤ x.degree)
    (z : t.frame.Request c) (h : Tight t.frame c z.val) :
    (z.val.internal.logOrder+1)^2 ≤ x.degree*(c.initialOrder.eval (d+2) (logSize x.degree+1))^2 := by
  rw [Rules.initialOrder,Monomial.product_eval,Monomial.substitute_eval]
  refine (Nat.pow_le_pow_left (h.combined z.property) 2).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul (ht.frame_scale hs)
    (Nat.pow_le_pow_left (c.order.mono_size _ (anchor t)) _)

theorem diagonal (e : ℕ) (layers : Monomial) (j : Internal d)
    (z : (whole j).Request c) (h : Tight (whole j) c z.val) :
    Second (parameters c e layers).domains d j.measure j.logOrder z.val.squareDegree := by
  let L := Nat.clog 2 j.measure+1
  have hq : 2*z.val.q ≤ (d+2)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (z.val.short.trans (by omega))
  have he : (parameters c e layers).domains.domain.eval (d+2) L =
      c.base.eval (d+2) L * (d+2)^2 := by
    simp only [parameters,Rules.parameters,Parameters.domains,Monomial.eval,pow_add]
    exact Nat.mul_right_comm _ _ _
  have hb := h.degree
  rw [whole_max] at hb
  rw [Second,z.val.squareDegree_eq,he,← mul_assoc,mul_comm (2*_)]
  exact Nat.mul_le_mul hb hq

theorem small_cover (n d : ℕ) (hl : d < n) : d+2+n ≤ (n+2)^2 := by
  nlinarith

variable {a b m u : ℕ} (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d)
    (e : ℕ) (layers : Monomial)

theorem first_shape (ha : Priced A a b m u) (t : Terminal x cutMonomial)
    (ht : Sharp t) (hl : d < x.degree) (hs : 1 ≤ x.degree)
    (f : ∀ j : Quartic.First (parameters c e layers) x, j.val.Reply)
    (j : Quartic.First (parameters c e layers) x)
    (hj : j ∈ (perform hd A e layers t hs).requests f) :
    d+2+j.val.degree ≤ (x.degree+2)^(2*u) ∧ j.val.Compact ∧
    First (parameters c e layers).domains d x.degree j.val.measure j.val.logOrder := by
  rw [Quartic.Exact.perform_requests] at hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  obtain ⟨htight,hcov⟩ := (ha.trace _ t.promote.compact t.frame _ _).2.2 z hz
  refine ⟨?_,?_,first_size t z.property e,order t ht hs z htight⟩
  · rw [pow_mul]
    exact hcov.trans (Nat.pow_le_pow_left (small_cover _ _ hl) u)
  · exact z.val.numbered.internal_compact z.val.collapse z.val.relations z.val.relations_spec
      z.val.classBound z.val.left z.val.right z.val.left_full z.val.right_full

end GI.LogSquared.Exact
