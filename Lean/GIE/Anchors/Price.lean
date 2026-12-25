module

public import GIE.Anchors.Program
public import GIE.Integration.Adaptive

@[expose] public section

/-! # A common budget for tuple comparisons and the parameter search -/

namespace GIE.Anchors

open GI GI.LogSquared.Feedback GI.RAM.First.Labels GIE.Machine

def score (n t k : ℕ) := (Nat.clog 2 (t+2))^2 + k * Nat.clog 2 (n+2)

def budget (a c n t k : ℕ) := 2^(a * score n t k) * (n+2)^c

/-- The analysis may charge the full enumeration. The machine must
still obtain the enumeration count from the unexpanded input. -/
def space (n s : ℕ) := 4 * (2^s * (n+2)^6)

variable {n m t k s : ℕ}

theorem score_mono (h : n ≤ m) : score n t k ≤ score m t k :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2
    (Nat.add_le_add_right h 2))) _

theorem budget_mono {a c : ℕ} (h : n ≤ m) : budget a c n t k ≤ budget a c m t k :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (score_mono h)))
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem tuple_bound (h : k * Nat.clog 2 (n+2) ≤ s) : span n k ≤ 2^s := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) (n+2))) k

theorem parameter_bound (h : score n t k ≤ s) : t+2 ≤ 2^s ∧ k ≤ 2^s ∧ span n k ≤ 2^s := by
  have j : k * Nat.clog 2 (n+2) ≤ s := (Nat.le_add_left _ _).trans h
  have v : Nat.clog 2 (t+2) ≤ s :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_add_right _ _).trans h)
  have u : k ≤ s := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k (Threshold.log_positive n)).trans j
  exact ⟨(Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) v),
    u.trans (Nat.lt_two_pow_self).le, tuple_bound j⟩

theorem room (n s : ℕ) : (n+2)^6 + 3 * 2^s ≤ space n s := by
  have a := Nat.mul_le_mul_right ((n+2)^6) (Nat.one_le_pow s 2 (by decide))
  have b := Nat.mul_le_mul_left (2^s) (Nat.one_le_pow 6 (n+2) (by omega))
  unfold space
  omega

theorem convert (a c : ℕ) (ht : (Nat.clog 2 (t+2))^2 ≤ s) :
    LogSquaredBudget a c (space n s) t ≤ 2^((a+c)*s) * (n+2)^(9*c) := by
  have b : space n s + 2 ≤ 2^s * (n+2)^9 := by
    have w := room n s
    have r : 8 ≤ (n+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 3
    have z := Nat.mul_le_mul_left (2^s * (n+2)^6) r
    rw [show 2^s * (n+2)^9 = 2^s * (n+2)^6 * (n+2)^3 by ring]
    have := Nat.one_le_pow s 2 (by decide)
    unfold space at *
    omega
  calc
    _ ≤ 2^(a*s) * (2^s * (n+2)^9)^c :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht))
        (Nat.pow_le_pow_left b _)
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add]; ring_nf

namespace Problem

def size (q : Problem) := space q.data.order (score q.data.order q.t q.k)

theorem fits (q : Problem) : q.input.length ≤ q.size ∧ q.width ≤ q.size := by
  have v := word_size q.data
  obtain ⟨r,s,w⟩ := parameter_bound (le_refl (score q.data.order q.t q.k))
  have b := room q.data.order (score q.data.order q.t q.k)
  simp only [input,encode,List.length_append,Codec.nat_length,size,width]
  omega

theorem base : Count input (fun q => q.data.order + 1) := by
  intro α Γ f w
  have x := (readNat (readNat w).2).2
  exact (Groups.Input.read (f := fun i => (f i).data) x).order.add (.const _ 1)

theorem exponent : Count input Problem.k :=
  fun _ w => (readNat (readNat w).2).1

theorem implementation {S : CoprimeSolver}
    (h : SubsetProgram 20 S) :
    Implements 0 size Problem.t input (fun q => q.output S) := by
  have a : Paid size Problem.t (fun q => q.input.length) :=
    (Paid.input _ _).mono fun q => (q.fits).1
  have b : Paid size Problem.t width := (Paid.input _ _).mono fun q => (q.fits).2
  have p : Implements 0 size Problem.t input padded :=
    Power.grow base exponent (fun _ => Nat.succ_pos _) a b
  exact compose p ((run h 0).cost (output_paid p a))

end Problem
end GIE.Anchors
