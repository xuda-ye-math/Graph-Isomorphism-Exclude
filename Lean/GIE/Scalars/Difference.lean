module

public import GIE.Scalars.Levels

@[expose] public section

/-! # Finite differences for a permutation of a finite set of coordinates -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

variable {I : Type}

def turn (s : Perm I) (v : I → K) := fun i => v (s i)

def zeroThrough (s : Perm I) (n : ℕ) (v : I → K) : Prop :=
  ∀ i, ∀ j : ℕ, 0 < j → j ≤ n → (s^j) i = i → v i = 0

theorem advance {s : Perm I} {v : I → K} {n : ℕ} (h : zeroThrough s n v) :
    zeroThrough s (n+1) (turn (s^(n+1)) v - v) := by
  intro i j hj hj' hfix
  rw [Pi.sub_apply,turn]
  rcases eq_or_lt_of_le hj' with e|e
  · rw [← e,hfix,sub_self]
  · have a : (s^j) ((s^(n+1)) i) = (s^(n+1)) i := by
      rw [← Perm.mul_apply, (Commute.pow_pow_self s j (n+1)).eq,Perm.mul_apply,hfix]
    rw [h i j hj (by omega) hfix,h _ j hj (by omega) a,sub_self]

theorem period [Fintype I] (s : Perm I) (i : I) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Fintype.card I ∧ (s^j) i = i := by
  let d := Fintype.card I
  let f (j : Fin (d+1)) := (s^j.val) i
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have make (x y : Fin (d+1)) (h : x < y) (m : f x = f y) :
      ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (s^j) i = i := by
    refine ⟨y.val-x.val,by omega,by omega,(s^x.val).injective ?_⟩
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le h.le]
    exact m.symm
  rcases lt_or_gt_of_ne ne with h|h
  · exact make a b h e
  · exact make b a h e.symm

theorem vanish [Fintype I] {s : Perm I} {v : I → K} (h : zeroThrough s (Fintype.card I) v) :
    v = 0 := by
  funext i
  obtain ⟨j,a,b,c⟩ := period s i
  exact h i j a b c

end GIE.Scalars
