module

public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Work in a capped orbit search

Reserve a complete comparison scan per expanded entry. At most one
expansion exceeds the cap. Its input list is still bounded by the cap.
An additional squared list reserve covers the one-letter corrections
and a membership test for every entry of the resulting generator list.
-/

namespace GI.Tables.Bounded

open GI.Sift

variable {G X : Type*} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X) (s : List G)

def searchWork (cap : ℕ) : ℕ → List G → ℕ
  | 0, _ => 0
  | fuel + 1, R =>
    let T := expandOnce ρ x s R
    ((expand s R).length + 1) ^ 2 +
      if T.length ≤ R.length then 0
      else if T.length ≤ cap then searchWork cap fuel T
      else 0

def scan (cap k : ℕ) := (cap * (1 + 2 * k) + 1) ^ 2

theorem scan_mono (cap : ℕ) {a b : ℕ} (hab : a ≤ b) :
    scan cap a ≤ scan cap b :=
  Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _)) _) _

theorem searchWork_le {cap : ℕ} (fuel : ℕ) (R : List G) (hR : R.length ≤ cap) :
    searchWork ρ x s cap fuel R ≤ fuel * scan cap s.length := by
  induction fuel generalizing R with
  | zero => simp [searchWork]
  | succ n ih =>
    rw [searchWork, Nat.succ_mul, Nat.add_comm (_ * scan _ _)]
    apply Nat.add_le_add
    · rw [expand_length, scan]
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hR) _) _
    split
    · exact Nat.zero_le _
    split
    · exact ih _ ‹_›
    exact Nat.zero_le _

def work (cap : ℕ) : ℕ := searchWork ρ x s cap cap [1] + scan cap s.length

def reserve (cap k : ℕ) := (cap + 1) * scan cap k

theorem work_le {cap k : ℕ} (hc : 1 ≤ cap) (hs : s.length ≤ k) :
    work ρ x s cap ≤ reserve cap k := by
  rw [work, reserve, Nat.succ_mul]
  exact Nat.add_le_add
    (le_trans (searchWork_le ρ x s _ _ hc) (Nat.mul_le_mul_left _ (scan_mono _ hs)))
    (scan_mono _ hs)

theorem output_le {cap k : ℕ} (hs : s.length ≤ k)
    {l : List G} (h : stabilize ρ x s cap = some l) :
    l.length ≤ cap * (1 + 2 * k) :=
  le_trans (stabilize_correct h).2 (Nat.mul_le_mul_left _ (by omega))

end GI.Tables.Bounded
