module

public import GIModel.Quartic
public import GITheory.Bound.Quartic.Scale
public import GITheory.Bound.Intersection.TwoPass
public import GITheory.Bound.Intersection.Recurrence

@[expose] public section

/-!
# I4. Two reductions and the faithful tree at the quartic scales

The first pass supplies length and logarithmic order bounds. The second
pass sees the intermediate presentation. The two integer tests use only
the degree parameter, the parent degree and the candidate degree.
-/

namespace GI.Quartic

open GI.Bound GI.Faithful

variable {d a b e k s v N M l : ℕ}

/-- The machine can compare logarithms without constructing a list of
length equal to the request scale. -/
theorem threshold_iff (d s : ℕ) : logSize s ≤ d ^ 2 ↔ s + 2 ≤ requestScale d :=
  Nat.clog_le_iff_le_pow (by decide)

theorem request_log (hd : 5 ≤ d) {p : Monomial}
    (h : M ≤ p.eval (requestScale d) N) :
    Nat.clog 2 M + 1 ≤ requestScale d ^ (p.param + p.size + 1) * (Nat.clog 2 N + 1) := by
  let P := requestScale d
  let L := Nat.clog 2 N + 1
  have hl : Nat.clog 2 M ≤ d ^ 2 * p.param + Nat.clog 2 N * p.size := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 (Nat.clog 2 N)]
    exact h.trans (p.mono_size _ (Nat.le_pow_clog (by decide) _))
  have hp : 0 < P := request_pos d
  have h₁ : d ^ 2 ≤ P * L :=
    (Nat.lt_two_pow_self.le : d ^ 2 ≤ P).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₂ : Nat.clog 2 N ≤ P * L :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hp)
  have hc : p.param + p.size + 1 ≤ P ^ (p.param + p.size) :=
    (Binary.succ_le_pow _).trans (Nat.pow_le_pow_left (two_le_request hd) _)
  calc
    _ ≤ P * L * p.param + P * L * p.size + P * L :=
      Nat.add_le_add (hl.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h₁)
        (Nat.mul_le_mul_right _ h₂))) (Nat.mul_pos hp (Nat.succ_pos _))
    _ = P * L * (p.param + p.size + 1) := by ring
    _ ≤ P * L * P ^ (p.param + p.size) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [Nat.pow_succ]; unfold P L; ac_rfl

/-- Squaring keeps the degree estimate integral. -/
def CandidateBound (d a b s v : ℕ) : Prop :=
  v ^ 2 ≤ s * (requestScale d ^ a * (logSize s + 1) ^ b) ^ 2

theorem two_pass (hd : 5 ≤ d) {p : DomainBounds}
    (hN : N ≤ p.length.eval (requestScale d) (s + 2))
    (ho : (l + 1) ^ 2 ≤ s * (p.order.eval (requestScale d) (logSize s + 1)) ^ 2)
    (hv : v ≤ (l + 1) * p.domain.eval (requestScale d) (Nat.clog 2 N + 1)) :
    CandidateBound d p.candidate.param p.candidate.size s v := by
  let P := requestScale d
  let U := logSize s + 1
  let q : Monomial := ⟨p.length.param + p.length.size + 1, 1⟩
  have hq : Nat.clog 2 N + 1 ≤ q.eval P U := by
    simpa only [q, P, U, logSize, Monomial.eval, Nat.pow_one] using request_log hd hN
  have hy : v ≤ (l + 1) * (p.domain.substitute q).eval P U := by
    rw [Monomial.substitute_eval]
    exact hv.trans (Nat.mul_le_mul_left _ (p.domain.mono_size P hq))
  change v ^ 2 ≤ s * (p.candidate.eval P U) ^ 2
  calc
    _ ≤ ((l + 1) * (p.domain.substitute q).eval P U) ^ 2 := Nat.pow_le_pow_left hy _
    _ = (l + 1) ^ 2 * ((p.domain.substitute q).eval P U) ^ 2 := Nat.mul_pow _ _ _
    _ ≤ s * (p.order.eval P U) ^ 2 * ((p.domain.substitute q).eval P U) ^ 2 :=
      Nat.mul_le_mul_right _ ho
    _ = _ := by rw [DomainBounds.candidate, Monomial.product_eval, Nat.mul_pow, Nat.mul_assoc]

/-- A failed fourth-power test bounds the parent degree, even if
the proposed child is larger than the parent. -/
theorem rejected_log (hd : 5 ≤ d) (hc : CandidateBound d a b s v)
    (h : route (requestScale d) s v = .direct) :
    logSize s ≤ d ^ 2 * fallbackLog a b := by
  obtain ⟨hs, _, hf⟩ := direct_iff.mp h
  let w := requestScale d ^ a * (logSize s + 1) ^ b
  have hw : s < w ^ 4 := by
    apply Nat.lt_of_mul_lt_mul_left (a := s ^ 2)
    calc
      s ^ 2 * s = s ^ 3 := (Nat.pow_succ _ _).symm
      _ < v ^ 4 := hf
      _ = (v ^ 2) ^ 2 := Nat.pow_mul v 2 2
      _ ≤ (s * w ^ 2) ^ 2 := Nat.pow_le_pow_left hc _
      _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hlog : 2 ^ logSize s ≤
      2 ^ (2 + d ^ 2 * a * 4) * (logSize s + 1) ^ (b * 4) := by
    calc
      _ ≤ 2 * (s + 2) := Binary.pow_clog_le (by omega)
      _ ≤ 2 ^ 2 * s := by omega
      _ ≤ 2 ^ 2 * w ^ 4 := Nat.mul_le_mul_left _ hw.le
      _ = _ := by
        unfold w requestScale
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc,
          ← Nat.pow_add, ← Nat.mul_assoc]
  have hp : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (2 + d ^ 2 * a * 4) * 2 + (b * 4 * 2) ^ 2 := Binary.absorb hlog
    _ ≤ d ^ 2 * 2 * 2 + d ^ 2 * a * 4 * 2 + d ^ 2 * (b * 4 * 2) ^ 2 := by
      have hz := Nat.mul_le_mul_right ((b * 4 * 2) ^ 2) hp
      rw [Nat.one_mul] at hz
      omega
    _ = _ := by unfold fallbackLog; ring

theorem rejected_degree (hd : 5 ≤ d) (hc : CandidateBound d a b s v)
    (h : route (requestScale d) s v = .direct) :
    v ≤ requestScale d ^ fallbackPower a b := by
  let P := requestScale d
  have hx : 2 ^ logSize s ≤ P ^ fallbackLog a b := by
    rw [show P = 2 ^ (d ^ 2) from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (rejected_log hd hc h)
  have hs : s ≤ P ^ fallbackLog a b :=
    (Nat.le_add_right s 2).trans ((Nat.le_pow_clog (by decide) _).trans hx)
  have hl := (Binary.succ_le_pow (logSize s)).trans hx
  calc
    _ ≤ v ^ 2 := Nat.le_self_pow (by decide) _
    _ ≤ s * (P ^ a * (logSize s + 1) ^ b) ^ 2 := hc
    _ ≤ P ^ fallbackLog a b * (P ^ a * (P ^ fallbackLog a b) ^ b) ^ 2 :=
      Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) _)
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
      rfl

/-- The same local solver can cover root exits and rejected children. -/
theorem small_limit (hs : s ≤ 1 ∨ s + 2 ≤ requestScale d) (a b : ℕ) :
    s ≤ requestScale d ^ (fallbackPower a b + 1) := by
  rcases hs with h|h
  · exact h.trans (Nat.one_le_pow _ _ (request_pos _))
  exact ((Nat.le_add_right s 2).trans h).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem rejected_limit (hd : 5 ≤ d) (hs : 1 < s) (hp : requestScale d < s + 2)
    (hc : CandidateBound d a b s v) (h : route (requestScale d) s v ≠ .recurse) :
    v ≤ requestScale d ^ (fallbackPower a b + 1) := by
  have hf : s ^ 3 < v ^ 4 :=
    Nat.lt_of_not_ge fun he => h (recurse_iff.mpr ⟨hs, hp, he⟩)
  exact (rejected_degree hd hc (direct_iff.mpr ⟨hs, hp, hf⟩)).trans
    (Nat.pow_le_pow_right (request_pos _) (Nat.le_succ _))

theorem route_spec (hd : 5 ≤ d) (hc : CandidateBound d a b s v) :
    match route (requestScale d) s v with
    | .trivial => s ≤ 1
    | .small => s + 2 ≤ requestScale d
    | .recurse => v < s ∧ v ^ 4 ≤ s ^ 3
    | .direct => v ≤ requestScale d ^ fallbackPower a b := by
  cases h : route (requestScale d) s v with
  | trivial => exact trivial_iff.mp h
  | small => exact (small_iff.mp h).2
  | recurse => exact ⟨recursive_lt h, (recurse_iff.mp h).2.2⟩
  | direct => exact rejected_degree hd hc h

/-- Only the local work exponent multiplies the fourth power of the
degree. The entire recursion contributes a polynomial in the root size. -/
theorem tree_cost {t : Tree} (h : t.Branches (requestScale d) a b)
    (hl : t.Local (workScale d ^ e) k) :
    t.cost ≤ QuarticBudget 1 e (k + 1 + 4 * (2 * (a + b))) t.degree d := by
  rw [QuarticBudget, Nat.one_mul, Nat.mul_comm e (d ^ 4), Nat.pow_mul 2 (d ^ 4) e]
  exact Tree.cost_le h hl

end GI.Quartic
