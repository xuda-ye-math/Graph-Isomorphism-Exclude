module

public import GIReduce.LogSquared.Classical.Limited
public import GITheory.LogSquared.Classical.Compare

@[expose] public section

/-!
# Cost of finding one representative per projective line

The charged dialogue returns group elements. One further application
of a representative matrix per entry reads its vector. The point
comparison in the dialogue is implemented mathematically by equalLine.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram Submodule Module

theorem search_price {b : ℕ} (hb : 0 < b) (a : ℕ) :
    orbitUnits b a ≤ 9*b^3*(a+1) := by
  have h1 : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have h2 : b^2 ≤ b^3 := Nat.pow_le_pow_right hb (by decide)
  unfold orbitUnits orbitRound
  nlinarith [Nat.mul_le_mul_left a h1,Nat.mul_le_mul_left a h2]

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    [Group J] [DecidableEq J] [DecidableEq (Submodule K V)] (Q : ProjectiveRight K J V)
    {forms : List (Dual K V)} {x : V} {b : ℕ}

theorem search_bound (hs : Spans K forms) (hx : x ≠ 0)
    (hc : Covered (Q.subspaces.act (K ∙ x)) b) (s : List J) :
    Computes Q.subspaces (stages (K ∙ x) s b) (Natural.search Q forms x s b)
      (9*b^3*(s.length+1)) ∧ (Natural.search Q forms x s b).length ≤ b := by
  have hb : 0 < b := by
    obtain ⟨T,ht,hm⟩ := hc
    exact (Finset.card_pos.mpr ⟨_,hm 1⟩).trans_le ht
  rw [search_eq Q hs hx]
  exact ⟨(rounds_bound _ _ hc s b).relax (search_price hb _),
    width _ _ hc (Sift.stages_nodup _ _ _ _)⟩

end GI.LogSquared.Classical.Natural

