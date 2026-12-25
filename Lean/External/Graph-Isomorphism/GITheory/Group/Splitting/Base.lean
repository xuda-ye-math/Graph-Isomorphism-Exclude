module

public import GITheory.Group.Splitting.Halve

@[expose] public section

/-!
# A cubic logarithmic base without classification

The small balanced set has size quadratic in the binary height. Taking
at most twice the height in translates separates every ordered pair.
-/

namespace GI.Splitting

open Equiv Primitive

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

theorem iterate (hd : Double H) {s : Finset X} (hs : Balanced H s) (k : ℕ) :
    ∃ t : Finset X, t.card ≤ k * s.card ∧
      2^k * (unresolved H t).card ≤ (Fintype.card X)^2 := by
  classical
  induction k with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    have h := (unresolved H ∅).card_le_univ
    simpa [Fintype.card_prod,pow_two] using h
  | succ k ih =>
    obtain ⟨t,ht,hp⟩ := ih
    obtain ⟨g,hg⟩ := halve hd hs t
    refine ⟨t ∪ s.image g.val.symm,?_,le_trans ?_ hp⟩
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le t (s.image g.val.symm)).trans
        (Nat.add_le_add ht Finset.card_image_le)
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ hg

def baseSize (n : ℕ) := 2 * height n * (6 * scale n)

theorem small_base [Nontrivial X] (hd : Double H) (hna : ¬ alternatingGroup X ≤ H) :
    ∃ t : Finset X, t.card ≤ baseSize (Fintype.card X) ∧
      ∀ g : H, (∀ x ∈ t, g.val x = x) → g = 1 := by
  classical
  have hl := double_limited hd hna
  rw [Nat.card_eq_fintype_card] at hl
  obtain ⟨s,hs,hb⟩ := exists_balanced H hl
  obtain ⟨t,ht,hp⟩ := iterate hd hb (2 * height (Fintype.card X))
  have hn : (Fintype.card X)^2 < 2^(2 * height (Fintype.card X)) := by
    rw [mul_comm 2 (height _),pow_mul]
    exact Nat.pow_lt_pow_left (height_bound _) (by decide)
  refine ⟨t, ht.trans (Nat.mul_le_mul_left _ hs),fun g hg => ?_⟩
  apply Subtype.ext
  apply Perm.ext
  intro x
  change g.val x = x
  by_contra he
  have hu : (x,g.val x) ∈ unresolved H t :=
    (unresolved_iff H t _).mpr ⟨Ne.symm he,g,hg,rfl⟩
  have hpos := Finset.card_pos.mpr ⟨_,hu⟩
  exact hn.not_ge ((Nat.le_mul_of_pos_right _ hpos).trans hp)

theorem baseSize_bound (n : ℕ) :
    baseSize n ≤ (12 * (2^194 + 4096)) * (height n)^3 := by
  have h1 : 1 ≤ (height n)^2 := Nat.one_le_pow _ _ (height_pos _)
  have he : 2^194 ≤ 2^194 * (height n)^2 := Nat.le_mul_of_pos_right _ h1
  have hscale : scale n ≤ (2^194 + 4096) * (height n)^2 := by
    rw [scale, mul_pow,add_mul]
    exact Nat.add_le_add_right he _
  exact (Nat.mul_le_mul_left (2*height n) (Nat.mul_le_mul_left 6 hscale)).trans_eq (by ring)

end GI.Splitting
