module

public import GIReduce.Bound.LogSquared.Cyclic.Sweep
public import GIReduce.Bound.LogSquared.Residual
public import GIReduce.Bound.Cyclic.Packet

@[expose] public section

/-!
# From ordinary small-index projection to projection with a cyclic kernel

The plain problem is asked once. Its possibly long reply produces one
paired coset. The original permutation cover bounds all further lists,
so the number of paid comparisons does not depend on the string fee.
-/

namespace GI.LogSquared.Cyclic
open GI.Bound GI.Faithful
open GI.LogSquaredBudget (sum product power)

variable {d k n a b : ℕ} (t : TopQuestion d) (B : Block)

theorem advance_length (u : Stage t n) (m p : ℕ) (hp : p.Prime) (he : m*p = n+2)
    {z} (hz : (advance t B u m p hp he).data.answer = some z) :
    z.generators.length ≤ (t.points+t.points)^2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hl : m ≤ n+1 := by
    have h := Nat.mul_le_mul_left m hp.two_le
    omega
  exact step_length B t m p hp u.data
    (fun y hy => ((u.exact_pairs y).mp hy).2.2 m hm hl) hz

theorem short_stage {r : t.plain.Reply} (hr : t.plain.Good r)
    (j : ℕ) {z} (hz : (sweep t B hr.1 j).data.answer = some z) :
    z.generators.length ≤ t.measure^56 := by
  cases j with
  | zero => exact t.recover_length hr hz
  | succ j =>
    rw [sweep] at hz
    have h := t.points_bound
    have hl := t.min_measure
    have he : t.points+t.points ≤ t.measure^3 := by
      rw [pow_succ,← Nat.mul_two]
      exact Nat.mul_le_mul h (by omega)
    exact (advance_length t B (sweep t B hr.1 j) _ _ (Nat.minFac_prime (by omega : j+2 ≠ 1))
      (Nat.div_mul_cancel (Nat.minFac_dvd _)) hz).trans ((Nat.pow_le_pow_left he 2).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)))

structure Plain (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : SmallIndex k N t → t.J.cyclicLifts = [] → t.Reply × ℕ

namespace Plain
variable (A : Plain d k)

def Correct := ∀ n (x : TopQuestion d) h he, x.Good (A.run n x h he).1

def Priced (a b : ℕ) := ∀ n x h he, (A.run n x h he).2 ≤ LogSquaredBudget a b n d

variable (ha : A.Correct) (e : ℕ)

/-- Charge each local iteration and final recovery at a common fixed
polynomial reserve. Realizing that reserve is a machine obligation. -/
def extend (ha : A.Correct) : Project d k where
  run N x h :=
    let z := A.run (N^13) x.plain (x.plain_small h) x.plain_empty
    let hx := (ha (N^13) x.plain (x.plain_small h) x.plain_empty).1
    (finish x B hx, z.2 + ((x.J.degree+1)*(N+2)^e +
      (finalPairs x B hx).visits * scale d^B.fee))

theorem correct : (extend B A e ha).Correct := fun _ _ _ => good _ B _

theorem priced (hp : A.Priced a b) :
    (extend B A e ha).Priced ((a+(0+0)*b)+((0+0)+(0+B.fee)))
      ((0+(13+2+1)*b)+((1+e)+(1+0)+1)+1) := by
  intro N x h
  let hx := (ha (N^13) x.plain (x.plain_small h) x.plain_empty).1
  have hn : N^13 ≤ Monomial.eval ⟨0,13⟩ (scale d) (N+2) := by
    simpa [Monomial.eval] using Nat.pow_le_pow_left (Nat.le_add_right N 2) 13
  have hw := (hp (N^13) x.plain (x.plain_small h) x.plain_empty).trans (nested hn)
  have hc : x.J.degree+1 ≤ LogSquaredBudget 0 1 N d := by
    have hh := x.degree_le.trans h.1
    simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul,pow_one]
    omega
  have hv := (visits x B hx).trans ((Nat.le_succ _).trans hc)
  have hf : scale d ^ B.fee ≤ LogSquaredBudget B.fee 0 N d := by
    rw [LogSquaredBudget.scale,pow_zero,mul_one]
  exact sum hw (sum (product hc (Exact.ordinary _ _ e)) (product hv hf))

end Plain
end GI.LogSquared.Cyclic
