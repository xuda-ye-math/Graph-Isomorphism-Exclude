module

public import GIReduce.Algebra.Finite.Roots
public import GITheory.Algebra.Finite.Primary

@[expose] public section

/-!
# A logarithmically bounded chain of prime roots

The parameter `N` is the multiplicative group order supplied as an integer.
Only powers of the specified prime are tested for divisibility. A complete
factorization of `N` appears solely in the correctness statements.
-/

namespace GI.FiniteAlgebra

open Module

def exponentAt (r N : ℕ) : ℕ :=
  Nat.findGreatest (fun j => r ^ j ∣ N) (Nat.log 2 N)

theorem exponentAt_le (r N : ℕ) : exponentAt r N ≤ Nat.log 2 N := Nat.findGreatest_le _

theorem exponentAt_eq {r N : ℕ} (hr : r.Prime) (hn : N ≠ 0) :
    exponentAt r N = N.factorization r := by
  have ht := Nat.ordProj_dvd N r
  have hb : N.factorization r ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hr.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ht))
  exact Nat.le_antisymm ((hr.pow_dvd_iff_le_factorization hn).mp
    (Nat.findGreatest_spec (P := fun j => r ^ j ∣ N) hb ht)) (Nat.le_findGreatest hb ht)

variable {G : Type*}

def rootSteps (next : G → Option G) : ℕ → G → G
  | 0, x => x
  | k+1, x => rootSteps next k ((next x).getD x)

theorem rootSteps_order [Group G] [Finite G] [IsCyclic G] {r : ℕ} (hr : r.Prime)
    (next : G → Option G) (hs : ∀ x y, next x = some y → y ^ r = x)
    (hc : ∀ x, next x = none → ∀ y, y ^ r ≠ x)
    (k : ℕ) (x : G) (hx : r ∣ orderOf x)
    (h : orderOf x * r ^ k ∣ Nat.card G) :
    orderOf (rootSteps next k x) = orderOf x * r ^ k := by
  induction k generalizing x with
  | zero => simp [rootSteps]
  | succ k ih =>
    rw [pow_succ', ← mul_assoc] at h ⊢
    obtain ⟨z, hz⟩ := root_of_order_dvd hr.pos
      ((dvd_mul_right (orderOf x * r) (r ^ k)).trans h)
    rw [rootSteps]
    cases he : next x with
    | none => exact (hc x he z hz).elim
    | some y =>
      have hy := order_root hr.pos hx (hs x y he)
      rw [← hy] at h ⊢
      exact ih y (hy ▸ dvd_mul_left _ _) h

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] [Finite K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] {e : ℕ} (b : Basis (Fin e) (ZMod p) K)

def extendUnit (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K)
    (N r : ℕ) (x : Kˣ) : Kˣ :=
  rootSteps (unitRoot p v r) (exponentAt r N - 1) x

theorem extendUnit_order {N r : ℕ} (hN : N = Nat.card Kˣ) (hr : r.Prime) {x : Kˣ}
    (hx : orderOf x = r) :
    orderOf (extendUnit p b N r x) = r ^ (Nat.card Kˣ).factorization r := by
  have hd : r ∣ Nat.card Kˣ := hx ▸ orderOf_dvd_natCard x
  have ht := (hr.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
  have h : orderOf x * r ^ (exponentAt r N - 1) = r ^ (Nat.card Kˣ).factorization r := by
    rw [hN, exponentAt_eq hr Nat.card_pos.ne', hx, ← pow_succ', Nat.sub_add_cancel ht]
  exact (rootSteps_order hr (unitRoot p b r) (fun _ _ => unitRoot_sound b)
    (fun _ => unitRoot_none b hr.ne_zero) _ _ hx.symm.dvd
      (h ▸ Nat.ordProj_dvd _ _)).trans h

def primaryUnit (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K)
    (N r : ℕ) : Kˣ :=
  extendUnit p v N r (primeUnit p v r)

theorem primaryUnit_order {N r : ℕ} (hN : N = Nat.card Kˣ) (hr : r.Prime) (hd : r ∣ N) :
    orderOf (primaryUnit p b N r) = r ^ (Nat.card Kˣ).factorization r :=
  extendUnit_order b hN hr (primeUnit_order b hr (hN ▸ hd))

theorem extendUnit_nonpower {N r : ℕ} (hN : N = Nat.card Kˣ) (hr : r.Prime) {x : Kˣ}
    (hx : orderOf x = r) :
    ∀ y : K, y ^ r ≠ (extendUnit p b N r x : K) := by
  intro y hy
  have hn : y ≠ 0 := fun hz =>
    (extendUnit p b N r x).ne_zero ((hz ▸ hy : (0 : K) ^ r = _).symm.trans
      (zero_pow hr.ne_zero))
  exact no_root_primary hr (hx ▸ orderOf_dvd_natCard x) (extendUnit_order b hN hr hx)
    (Units.mk0 y hn) (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hy]))

end
end GI.FiniteAlgebra
