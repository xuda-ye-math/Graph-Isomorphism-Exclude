module

public import GIE.Trees.Settings

@[expose] public section

/-! # Searching for a common width without reading the excluded order -/

noncomputable section
namespace GIE.Trees

open GI GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv

variable {n b t : ℕ} {x i j : Fin n}

open GIE.Machine

structure PairInput where
  n : ℕ
  pos : 0 < n
  ink : Fin 2 → Ink n

def degree (b : ℕ) := b^5

theorem fits (b : ℕ) : b ≤ degree b := Nat.le_self_pow (by decide) b

theorem threshold {b : ℕ} (h : 2 ≤ b) : 5 ≤ degree b :=
  le_trans (by decide : 5 ≤ 2^5) (Nat.pow_le_pow_left h 5)

structure Round extends PairInput, Settings where
  pass : ∀ s, (ink s).Pass b t k

namespace PairInput

variable (u : PairInput)

def trial (b : ℕ) := ∀ s, (u.ink s).Pass b (degree b) 0

theorem top (h : u.n ≤ degree b) : u.trial b := fun _ => Ink.pass (large _ _ h)

theorem exists_trial : ∃ i : Fin (u.n+1), u.trial (i.val+2) :=
  ⟨⟨u.n,Nat.lt_succ_self _⟩,u.top (le_trans (Nat.le_add_right u.n 2) (fits _))⟩

def choice : Round where
  toPairInput := u
  b := (Machine.first u.exists_trial).val + 2
  t := degree ((Machine.first u.exists_trial).val + 2)
  k := 0
  bound := threshold (Nat.le_add_left ..)
  fits := Trees.fits _
  pass := first_hit u.exists_trial

theorem least (a : 2 ≤ b) (c : u.trial b) : u.choice.b ≤ b := by
  let j := Machine.first u.exists_trial
  change j.val + 2 ≤ b
  by_contra! e
  let k : Fin (u.n+1) := ⟨b-2,by omega⟩
  apply first_miss u.exists_trial k (show k.val < j.val from by unfold k; simp; omega)
  rw [show k.val + 2 = b from Nat.sub_add_cancel a]
  exact c

theorem small : u.choice.b ≤ u.n+2 :=
  u.least (by omega) (u.top ((Nat.le_add_right u.n 2).trans (fits _)))

theorem linear : degree u.choice.b ≤ 32*(u.n+1) := by
  have w : 2 ≤ u.choice.b := Nat.le_add_left ..
  by_cases e : u.choice.b = 2
  · rw [e]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos u.n))
  have a : degree (u.choice.b-1) < u.n := by
    by_contra! h
    have := u.least (b := u.choice.b-1) (by omega) (u.top h)
    omega
  calc
    _ ≤ degree (2*(u.choice.b-1)) := Nat.pow_le_pow_left (by omega) _
    _ = 32 * degree (u.choice.b-1) := Threshold.double_fifth _
    _ ≤ _ := Threshold.next_small _ u.n a

def Promise (h : ℕ) := ∀ s, ExcludesCliqueSubdivision (u.ink s).graph h

theorem bounded {h} (w : u.Promise h) (e : 2 ≤ b)
    (a : BoundaryBound h b (degree b)) (s : SeedClass h (degree b)) : u.choice.b ≤ b :=
  u.least e fun i => Ink.pass (structural a s (w i))

end PairInput

end GIE.Trees
