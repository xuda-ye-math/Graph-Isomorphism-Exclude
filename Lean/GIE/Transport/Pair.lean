module

public import GIE.Transport.Step
public import GITheory.Table.Branches

@[expose] public section

/-! # The first comparison and the stopping rule -/

namespace GIE.Transport

open Equiv GI GI.FiniteAlgebra

variable {I G : Type*} [Group G] (K : Type*) [Field K] (ρ : G →* Perm I)

abbrev Pairs (I : Type*) := Option I × Option I

def pairAction : LinearRight K G (Pairs I → K) where
  act g :=
    { toFun := fun x i => x (Option.map (ρ g) i.1, Option.map (ρ g) i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_one x := by
    ext ⟨i,j⟩
    cases i <;> cases j <;> simp
  act_mul g h x := by
    ext ⟨i,j⟩
    cases i <;> cases j <;> simp

variable [DecidableEq I] (A B : Family I)

def pairVector := moment K A (square first)

theorem first_pair (g : G) :
    (pairAction K ρ).act g (pairVector K A) = pairVector K (move A (ρ g)) := by
  ext ⟨x,y⟩
  change entry K A (square first (Option.map (ρ g) x,Option.map (ρ g) y)) =
    entry K (move A (ρ g)) (square first (x,y))
  rw [move_entry]
  cases x <;> cases y <;> simp [first,square,push]

theorem pair_exact (g : G) :
    (pairAction K ρ).act g (pairVector K A) = pairVector K B ↔
      Agree K (move A (ρ g)) B 2 := by
  have h : Level (first (I := I)) 1 :=
    ⟨first_covers,by rintro (_|x) <;> simp [first]⟩
  rw [first_pair]
  exact h.square.test K _ _

def survive (i : ℕ) : Set G := {g | Agree K (move A (ρ g)) B (2*2^i)}

theorem survive_decrease (i : ℕ) :
    survive K ρ A B (i+1) ⊆ survive K ρ A B i := by
  intro g hg s hs
  exact hg _ (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem survive_result [Fintype I] {i : ℕ}
    (hi : min (Fintype.card I) (Nat.log 2 (A.card+B.card)) ≤ 2*2^i) :
    survive K ρ A B i = {g | move A (ρ g) = B} := by
  ext g
  constructor
  · exact fun h => detect (K := K) h (by simpa using hi)
  · intro h s _
    rw [show move A _ = B from h]

theorem survive_end [Fintype I] :
    survive K ρ A B (Fintype.card I) = {g | move A (ρ g) = B} := by
  apply survive_result
  have := Nat.lt_two_pow_self (n := Fintype.card I)
  omega

end GIE.Transport
