module

public import GIReduce.Position.Equalizer.Step

@[expose] public section

/-!
# A single-exponential bound on recursive visits

The estimate uses the current subset size rather than the size of
the entire action. In particular a point orbit used at a leaf does
not introduce more recursive calls.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} [Group G] [Group S] (w : S →* Wreath G X)
  [Fintype X] [DecidableEq X]
  (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
  (I J : Finset X) (p : GeneratorCoset (S × S))

def Counted := ∀ q, ready w I q → (f I q).visits ≤ 2^(6*I.card)

theorem halves_time {n a b : ℕ} (hn : 2 ≤ n) (ha : a = n/2) (hb : b = n-a) :
    1+2^n*(2^(6*a)+2^(6*b)) ≤ 2^(6*n) := by
  have h₁ : 2^(6*a) ≤ 2^(6*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(6*a)+2^(6*b) ≤ 2^(6*b+1) := by rw [pow_succ]; omega
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) 1).trans ?_
  rw [← pow_add]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (show n+(6*b+1)+1 ≤ 6*n by omega))
  rw [pow_succ 2 (n+(6*b+1))]
  have hp : 0 < 2^(n+(6*b+1)) := Nat.pow_pos (by decide)
  omega

omit [Fintype X] in
theorem trial_visits (hl : Correct w f J) (cl : Counted w f J) (cr : Counted w f (I \ J))
    (hp : ready w J p) (hp' : ready w (I \ J) p) :
    (trial f I J p).visits ≤ 2^(6*J.card)+2^(6*(I \ J).card) := by
  unfold trial thenSolve
  cases hv : (f J p).answer with
  | none => exact (cl p hp).trans (Nat.le_add_right _ _)
  | some q =>
    have he := hl p hp
    rw [hv] at he
    change q.solutions = constrained w J p at he
    exact Nat.add_le_add (cl p hp) (cr q (ready_mono w hp' (fun _ h => (he.le h).1)))

theorem split_visits (hn : 2 ≤ I.card) (hj : J ⊆ I) (hm : J.card = I.card/2)
    (hl : Correct w f J) (cl : Counted w f J) (cr : Counted w f (I \ J))
    (hp : ready w I p) : (split w f I J p).visits ≤ 2^(6*I.card) := by
  have h : ∀ r ∈ (spread (positions w) J p).map (trial f I J),
      r.visits ≤ 2^(6*J.card)+2^(6*(I \ J).card) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁,h₂⟩ := halves_ready w I J p hp hq
    exact trial_visits w f I J q hl cl cr h₁ h₂
  refine (collect_visits _ h).trans ?_
  rw [List.length_map]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (branch_count w I J p hp hj)) _).trans
    (halves_time hn hm (Finset.card_sdiff_of_subset hj))

end GI.Position.Equalizer
