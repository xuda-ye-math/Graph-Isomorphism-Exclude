module

public import GIReduce.Position.Equalizer.Run

@[expose] public section

/-!
# Correctness and size of the equalizer

The same induction proves the count along the actual execution. The
full-set answer consists exactly of pairs with equal components.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} {P : Type*}
  [Group G] [Group S] [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
  {w : S →* Wreath G X} (R : Domain w P) (d : Tables.Subset.Domain X)
  (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test)

include ok in
theorem compute_spec (n : ℕ) : Certified w (compute R d test n) n := by
  induction n with
  | zero =>
    intro I hi
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
    subst I
    constructor
    · intro q _
      rw [compute,empty]
      exact compact_exact test ok q
    · intro q _
      exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    intro I hi
    have pair (p : GeneratorCoset (S × S)) (hp : ready w I p) :
        answers (compute R d test (n+1) I p).answer = constrained w I p ∧
        (compute R d test (n+1) I p).visits ≤ 2^(6*I.card) := by
      have h := compact_exact test ok p
      have hs := step_spec R d ih hi _ (ready_mono w hp h.le)
      rw [compute,reduce_exact test ok]
      refine ⟨hs.1.trans ?_,hs.2⟩
      rw [constrained,h]
      rfl
    exact ⟨fun p hp => (pair p hp).1,fun p hp => (pair p hp).2⟩

include ok in
theorem compute_short [Finite S] (n : ℕ) (I : Finset X) (p : GeneratorCoset (S × S)) :
    BudgetTest.Short (compute R d test n I p).answer := by
  cases n with
  | zero =>
    intro a ha
    cases Option.some.inj (show some (compact test p) = some a from ha)
    exact compact_short test ok p
  | succ n => exact reduce_short test ok _

omit [DecidableEq X] in
theorem all_agree (hw : Function.Injective w) (x : S × S) :
    agrees w Finset.univ x ↔ x.1 = x.2 := by
  constructor
  · intro h
    apply mul_inv_eq_one.mp
    apply hw
    rw [map_one]
    have he := (WreathAction.lock_iff w).mp h
    exact Wreath.ext (funext fun i => (he i (Finset.mem_univ i)).2)
      (Equiv.Perm.ext fun i => (he i (Finset.mem_univ i)).1)
  · intro h
    rw [agrees,h,mul_inv_cancel]
    exact Subgroup.one_mem _

end GI.Position.Equalizer
