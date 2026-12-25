module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Group.Commute.Basic

@[expose] public section

/-!
# Extended Euclidean steps on two commuting elements

Keep the remainders as natural numbers and the two Bézout combinations
as actual group elements. Every two nonterminal steps at least halve
the first remainder. The update agrees with Nat.xgcdAux including its
choice of coefficients when an input vanishes.
-/

namespace GI.RAM.Quartic.Binary.Euclid

structure Row (G : Type) where
  m : ℕ
  n : ℕ
  x : G
  y : G

variable {G : Type} [Group G]

def step (s : Row G) : Row G :=
  if s.m = 0 then s else ⟨s.n % s.m,s.m,s.y / s.x ^ (s.n / s.m),s.x⟩

theorem fixed (s : Row G) (h : s.m = 0) (k : ℕ) : step^[k] s = s :=
  Function.iterate_fixed (show step s = s by rw [step,ite_eq_left h]) k

theorem bounds (s : Row G) (k : ℕ) :
    (step^[k] s).m.size ≤ s.m.size ∧ (step^[k] s).n.size ≤ s.m.size + s.n.size := by
  induction k with
  | zero => exact ⟨le_rfl,Nat.le_add_left ..⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',step]
    split
    · exact ih
    · rename_i h
      exact ⟨(Nat.size_le_size (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le).trans ih.1,
        ih.1.trans (Nat.le_add_right ..)⟩

theorem halves (s : Row G) (h : 0 < s.m) : 2 * (step (step s)).m < s.m := by
  have hr := Nat.mod_lt s.n h
  have first : step s = ⟨s.n % s.m,s.m,s.y / s.x ^ (s.n / s.m),s.x⟩ := by
    rw [step,ite_eq_right h.ne']
  rw [first,step]
  by_cases hz : s.n % s.m = 0
  · simp only [hz,ite_true,Nat.mul_zero]
    exact h
  · rw [ite_eq_right hz]
    change 2 * (s.m % (s.n % s.m)) < s.m
    have hp := Nat.pos_of_ne_zero hz
    have hq : 1 ≤ s.m / (s.n % s.m) :=
      (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul]; exact hr.le)
    have h₁ := Nat.mul_le_mul_left (s.n % s.m) hq
    have h₂ := Nat.mod_add_div s.m (s.n % s.m)
    have h₃ := Nat.mod_lt s.m hp
    omega

theorem done (k : ℕ) (s : Row G) (h : s.m < 2^k) : (step^[2*k] s).m = 0 := by
  induction k generalizing s with
  | zero =>
    rw [Nat.pow_zero] at h
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  | succ k ih =>
    by_cases hz : s.m = 0
    · rw [fixed s hz,hz]
    rw [Nat.mul_succ,Function.iterate_add_apply]
    apply ih
    change (step (step s)).m < 2^k
    have := halves s (Nat.pos_of_ne_zero hz)
    rw [Nat.pow_succ] at h
    omega

theorem update {x y : G} (hc : Commute x y) (a b c d : ℤ) (q : ℕ) :
    x ^ c * y ^ d / (x ^ a * y ^ b) ^ q =
      x ^ (c - q * a) * y ^ (d - q * b) := by
  rw [(hc.zpow_zpow a b).mul_pow,zpow_sub,zpow_sub,zpow_mul' x,zpow_mul' y,
    zpow_natCast,zpow_natCast]
  simpa only [div_eq_mul_inv] using
    ((hc.zpow_zpow a b).pow_pow q q).mul_div_mul_comm (a := x ^ c)
      (((hc.zpow_zpow a d).pow_left q).symm.inv_right)

theorem correct_aux {x y : G} (hc : Commute x y) (k m n : ℕ) (a b c d : ℤ) :
    let s : Row G := ⟨m,n,x ^ a * y ^ b,x ^ c * y ^ d⟩
    let z := Nat.xgcdAux m a b n c d
    (step^[k] s).m = 0 → (step^[k] s).n = z.1 ∧
      (step^[k] s).y = x ^ z.2.1 * y ^ z.2.2 := by
  induction k generalizing m n a b c d with
  | zero =>
    intro s z h
    change m = 0 at h
    subst m
    simp only [s,z,Function.iterate_zero_apply,Nat.xgcd_zero_left,and_self]
  | succ k ih =>
    intro s z
    by_cases h : m = 0
    · rw [fixed s h]
      subst m
      simp only [s,z,Nat.xgcd_zero_left,implies_true,and_self]
    · have next : step s = ⟨n % m,m,
          x ^ (c - (n / m : ℕ) * a) * y ^ (d - (n / m : ℕ) * b),x ^ a * y ^ b⟩ := by
        unfold s
        rw [step,ite_eq_right h]
        exact congrArg (fun u => Row.mk (n % m) m u (x ^ a * y ^ b)) (update hc a b c d _)
      unfold z
      rw [Function.iterate_succ_apply,next,Nat.xgcdAux_rec (Nat.pos_of_ne_zero h)]
      exact ih _ _ _ _ _ _

theorem correct (m n : ℕ) (x y : G) (hc : Commute x y) :
    let r := step^[2*m.size] (⟨m,n,x,y⟩ : Row G)
    r.n = Nat.gcd m n ∧ r.y = x ^ Nat.gcdA m n * y ^ Nat.gcdB m n := by
  have h := correct_aux hc (2*m.size) m n 1 0 0 1
  simp only [zpow_one,zpow_zero,mul_one,one_mul,Nat.xgcdAux_val,Nat.xgcd_val] at h
  exact h (done _ _ (Nat.lt_size_self _))

end GI.RAM.Quartic.Binary.Euclid
