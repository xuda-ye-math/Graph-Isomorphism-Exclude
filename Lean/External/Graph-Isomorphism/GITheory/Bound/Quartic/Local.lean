module

public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# G3 and P4. Charging a local computation

The tensor dimension pays for the number of positions. The logarithms of
the local group orders are charged to the work scale. Bounds for string
transport on a small domain also allow polynomial factors in the logarithm
of the explicit input length.
-/

namespace GI.Quartic

open GI.Bound.CurrentTop

variable {d D m ℓ k n a b c N v : ℕ}

theorem width_cube (hd : 5 ≤ d) (hℓ : ℓ ≤ k * eta d) :
    ℓ ^ 3 ≤ 64 * k ^ 3 * d ^ 4 := by
  calc
    _ ≤ (k * eta d) ^ 3 := Nat.pow_le_pow_left hℓ _
    _ = k ^ 3 * eta d ^ 3 := Nat.mul_pow _ _ _
    _ ≤ k ^ 3 * (64 * d ^ 4) := Nat.mul_le_mul_left _ (eta_cube hd)
    _ = _ := by ring

theorem split_price (hD : 2 ^ D ≤ m) (hn : n ≤ d ^ 4 * a + D * c) :
    2 ^ n ≤ workScale d ^ a * m ^ c := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 D]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)

/-- The power of the dimension is independent of the degree and the
constant in the bound for local group orders. -/
theorem local_cost (hd : 5 ≤ d) (hD : 2 ^ D ≤ m) (hℓ : ℓ ≤ k * eta d) (c : ℕ) :
    2 ^ (c * (D + ℓ ^ 3)) ≤ workScale d ^ (c * (64 * k ^ 3)) * m ^ c := by
  apply split_price hD
  calc
    _ ≤ c * (D + 64 * k ^ 3 * d ^ 4) :=
      Nat.mul_le_mul_left c (Nat.add_le_add_left (width_cube hd hℓ) D)
    _ = _ := by ring

theorem local_log_cost (hd : 5 ≤ d) (hm : 0 < m) (hD : D ≤ Nat.log 2 m)
    (hℓ : ℓ ≤ k * eta d) (c b : ℕ) (hN : m ≤ N) :
    2 ^ (c * (D + ℓ ^ 3)) * N ^ b ≤ workScale d ^ (c * (64 * k ^ 3)) * N ^ (c + b) := by
  have hs : 2 ^ D ≤ N := ((Nat.pow_le_pow_right (by decide : 0 < 2) hD).trans
    (Nat.pow_log_le_self 2 hm.ne')).trans hN
  rw [Nat.pow_add N, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (local_cost hd hs hℓ c)

/-- The coefficient from the explicit classification estimate for
automorphisms only changes the absolute exponent of the work scale. -/
theorem classified_local_cost (hd : 5 ≤ d) (hD : 2 ^ D ≤ m)
    (hℓ : ℓ ≤ 20282 * eta d) (c : ℕ) :
    2 ^ (c * (D + ℓ ^ 3)) ≤ workScale d ^ (c * (64 * 20282 ^ 3)) * m ^ c :=
  local_cost hd hD hℓ c

theorem batch_cube (D ℓ : ℕ) :
    (ℓ + Nat.clog 2 (D + 1)) ^ 3 ≤ 8 * ℓ ^ 3 + 216 * D := by
  let r := Nat.clog 2 (D + 1)
  have hr : r ^ 3 ≤ 27 * D := clog_cube_succ D
  rcases le_total r ℓ with h|h
  · calc
      _ ≤ (2 * ℓ) ^ 3 := Nat.pow_le_pow_left (by rw [Nat.two_mul]; exact Nat.add_le_add_left h _) _
      _ = 8 * ℓ ^ 3 := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.le_add_right _ _
  · calc
      _ ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left (by rw [Nat.two_mul]; exact Nat.add_le_add_right h _) _
      _ = 8 * r ^ 3 := Nat.mul_pow _ _ _
      _ ≤ _ := by omega

/-- P4 uses a single batch parameter throughout the computation. The
ceiling logarithm in that parameter also costs a fixed power of m. -/
theorem batch_cost (hd : 5 ≤ d) (hD : 2 ^ D ≤ m) (hℓ : ℓ ≤ k * eta d) (c : ℕ) :
    2 ^ (c * (D + (ℓ + Nat.clog 2 (D + 1)) ^ 3)) ≤
      workScale d ^ (c * (512 * k ^ 3)) * m ^ (217 * c) := by
  apply split_price hD
  have hb := (batch_cube D ℓ).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (width_cube hd hℓ)) _)
  calc
    _ ≤ c * (D + (8 * (64 * k ^ 3 * d ^ 4) + 216 * D)) :=
      Nat.mul_le_mul_left c (Nat.add_le_add_left hb D)
    _ = _ := by ring

theorem request_pad {x : ℕ} (hd : 5 ≤ d) (hx : 0 < x)
    (hv : v ≤ requestScale d ^ k * x) :
    v + 2 ≤ requestScale d ^ (k + 1) * x := by
  have h₁ : 1 ≤ requestScale d ^ k * x := Nat.mul_pos (Nat.pow_pos (request_pos _)) hx
  have h₃ : 3 ≤ requestScale d := by have := degree_le_request hd; omega
  rw [Nat.pow_succ, Nat.mul_right_comm]
  exact (show v + 2 ≤ requestScale d ^ k * x * 3 by omega).trans
    (Nat.mul_le_mul_left _ h₃)

/-- Even a large fixed multiple of a squared logarithm costs at most
one copy of the argument plus a constant independent of that argument. -/
theorem absorb_log_square (B T : ℕ) :
    B * (Nat.clog 2 (T + 1)) ^ 2 ≤ B * (27 * B) ^ 2 + T := by
  let r := Nat.clog 2 (T + 1)
  rcases le_total r (27 * B) with h|h
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (Nat.le_add_right _ _)
  have he : B * r ^ 2 ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 27)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← Nat.pow_succ']; exact clog_cube_succ _)
  exact he.trans (Nat.le_add_left _ _)

private theorem square_sum_le (x y : ℕ) :
    (x + y) ^ 2 ≤ 4 * x ^ 2 + 4 * y ^ 2 := by
  rcases le_total x y with h|h
  · refine (Nat.pow_le_pow_left (Nat.add_le_add_right h y) 2).trans ?_
    rw [← Nat.two_mul, Nat.mul_pow]
    exact Nat.le_add_left _ _
  refine (Nat.pow_le_pow_left (Nat.add_le_add_left h x) 2).trans ?_
  rw [← Nat.two_mul, Nat.mul_pow]
  exact Nat.le_add_right _ _

/-- Only the two fixed domain exponents enter this coefficient. -/
def luksExponent (a b : ℕ) :=
  let B := 120000 * b ^ 2
  120000 * (a + 1) ^ 2 + B * (27 * B) ^ 2

variable {L T : ℕ}

/-- The explicit Luks fee, including its generator term, on a domain
whose binary width is at most x. The short list has at most 2n entries. -/
private theorem luks_bits {x : ℕ} (hd : 5 ≤ d) (hx : d ^ 2 ≤ x)
    (hn : n + 1 ≤ 2 ^ x) (hL : L ≤ 2 * n) :
    6640 * (n + 1) ^ (3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5) +
      60 * L * (n + 1) ^ 2 ≤ 2 ^ (30000 * x ^ 2) := by
  let e := 3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5
  have hnlog : Nat.log 2 n ≤ x := (Nat.log_le_clog 2 n).trans
    (Nat.clog_le_of_le_pow ((Nat.le_succ _).trans hn))
  have hp : 0 < x := (Nat.pow_pos (by omega : 0 < d)).trans_le hx
  have he : 3 ≤ e := by unfold e; omega
  have hmax : e ≤ 28238 * x := by unfold e; omega
  have hg : 60 * L * (n + 1) ^ 2 ≤ 120 * (n + 1) ^ e := by
    calc
      _ ≤ 60 * (2 * (n + 1)) * (n + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 120 * (n + 1) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
  have hprice : 13 + x * e ≤ 30000 * x ^ 2 := by
    have h := Nat.mul_le_mul_left x hmax
    have h₂ : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ hp
    rw [show x * (28238 * x) = 28238 * x ^ 2 by ring] at h
    omega
  calc
    _ ≤ (6640 + 120) * (n + 1) ^ e := by rw [Nat.add_mul]; exact Nat.add_le_add le_rfl hg
    _ ≤ 2 ^ 13 * (2 ^ x) ^ e := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hn e)
    _ = 2 ^ (13 + x * e) := by rw [← Nat.pow_mul 2 x e, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hprice

private theorem luks_width (hd : 5 ≤ d) (a b T : ℕ) :
    30000 * (d ^ 2 * (a + 1) + Nat.clog 2 (T + 1) * b) ^ 2 ≤
      d ^ 4 * luksExponent a b + T := by
  let B := 120000 * b ^ 2
  let r := Nat.clog 2 (T + 1)
  have hB : B * r ^ 2 ≤ d ^ 4 * (B * (27 * B) ^ 2) + T :=
    (absorb_log_square B T).trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < d))) _)
  calc
    _ ≤ 30000 * (4 * (d ^ 2 * (a + 1)) ^ 2 + 4 * (r * b) ^ 2) :=
      Nat.mul_le_mul_left _ (square_sum_le _ _)
    _ = d ^ 4 * (120000 * (a + 1) ^ 2) + B * r ^ 2 := by unfold B; ring
    _ ≤ d ^ 4 * (120000 * (a + 1) ^ 2) + (d ^ 4 * (B * (27 * B) ^ 2) + T) :=
      Nat.add_le_add le_rfl hB
    _ = _ := by rw [← Nat.add_assoc, ← Nat.mul_add]; rfl

theorem luks_with_log (hd : 5 ≤ d) (hn : n ≤ requestScale d ^ a * (T + 1) ^ b)
    (hL : L ≤ 2 * n) :
    6640 * (n + 1) ^ (3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5) +
      60 * L * (n + 1) ^ 2 ≤ workScale d ^ luksExponent a b * 2 ^ T := by
  let x := d ^ 2 * (a + 1) + Nat.clog 2 (T + 1) * b
  have hx : d ^ 2 ≤ x :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)).trans (Nat.le_add_right _ _)
  have hn' : n + 1 ≤ 2 ^ x := by
    rw [show x = _ + _ from rfl, Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 (Nat.clog 2 (T + 1))]
    exact ((Nat.le_succ _).trans (request_pad hd (Nat.pow_pos (Nat.succ_pos T)) hn)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  apply (luks_bits hd hx hn' hL).trans
  rw [workScale, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (luks_width hd a b T)

/-- Polynomial factors in the logarithm of the input length are allowed
in the domain bound. The resulting size exponent is always two. -/
theorem luks_cost (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : n ≤ requestScale d ^ a * (Nat.clog 2 N + 1) ^ b) (hL : L ≤ 2 * n) :
    6640 * (n + 1) ^ (3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5) +
      60 * L * (n + 1) ^ 2 ≤ workScale d ^ luksExponent a b * N ^ 2 := by
  apply (luks_with_log hd hn hL).trans
  apply Nat.mul_le_mul_left
  rw [Nat.pow_two]
  exact (Binary.pow_clog_le (by omega : 1 < N)).trans (Nat.mul_le_mul_right _ (by omega))

theorem luks_direct (hd : 5 ≤ d) (hn : n ≤ requestScale d ^ a) (hL : L ≤ 2 * n) :
    6640 * (n + 1) ^ (3 * (9409 * d ^ 2 + Nat.log 2 n + 1) + 5) +
      60 * L * (n + 1) ^ 2 ≤ workScale d ^ luksExponent a 0 := by
  simpa only [Nat.pow_zero, Nat.mul_one] using
    (luks_with_log (a := a) (b := 0) (T := 0) hd (by simpa using hn) hL)

/-- The abstract string transport bound in G3 also fits the same
scales, with arbitrary fixed powers of the two domain factors. -/
theorem small_power (hd : 5 ≤ d) (k c : ℕ) :
    (requestScale d ^ k) ^ (c * eta d) ≤ workScale d ^ (k * c) := by
  rw [requestScale, workScale, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [← Nat.mul_assoc (d ^ 2)]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ d ^ 2 * k * (c * d ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (eta_le_square hd))
    _ = _ := by ring

theorem small_transport (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hv : v ≤ requestScale d ^ a * (Nat.clog 2 N + 1) ^ b) (c : ℕ) :
    (v + 2) ^ (c * eta d) ≤ workScale d ^ ((a + 1) * c + (b * c) ^ 2) * N ^ 2 := by
  have hw := request_pad hd (Nat.pow_pos (Nat.succ_pos _)) hv
  have hc : (b * (c * eta d)) ^ 2 ≤ d ^ 4 * (b * c) ^ 2 := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left c (eta_le_square hd))) _).trans ?_
    exact le_of_eq (by ring)
  have ht : 2 ^ Nat.clog 2 N ≤ N ^ 2 := by
    rw [Nat.pow_two]
    exact (Binary.pow_clog_le (by omega : 1 < N)).trans (Nat.mul_le_mul_right _ (by omega))
  apply (Nat.pow_le_pow_left hw (c * eta d)).trans
  rw [Nat.mul_pow, Nat.pow_add (workScale d), Nat.mul_assoc (workScale d ^ _),
    ← Nat.pow_mul (Nat.clog 2 N + 1)]
  apply Nat.mul_le_mul (small_power hd _ _)
  apply (Binary.polynomial_le _ _).trans
  rw [workScale, ← Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) ht

end GI.Quartic
