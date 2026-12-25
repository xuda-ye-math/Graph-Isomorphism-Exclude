module

public import GITheory.Group.Splitting.Base
public import GITheory.Group.Simple.Subnormal
public import GITheory.Group.Simple.TestBudgetReduction

@[expose] public section

/-!
# Unconditional cubic logarithmic tests for simple quotients

At and above the alternating group every nontrivial perfect quotient
is faithful from degree five on. The complementary doubly transitive
case has a small base. The general reduction pays one extra letter
whenever it passes to a domain with at most half the previous size.
-/

namespace GI.Splitting

open Equiv Primitive RightAction

def coefficient := 12 * (2^194 + 4096 : ℕ)
def budget (n : ℕ) := coefficient * (height n)^3 + 1

theorem positive : 0 < coefficient := by unfold coefficient; positivity

theorem four_le (n : ℕ) : 4 ≤ budget n := by
  have h := Nat.le_mul_of_pos_right coefficient (pow_pos (height_pos n) 3)
  have : 4 ≤ coefficient := by unfold coefficient; omega
  unfold budget
  omega

theorem budget_spec : TestBudget budget where
  mono := fun _ _ h => Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.log_mono_right h) _) _)) _
  one := Nat.le_add_left _ _
  double n hn := by
    have h : height n < height (2*n) := by
      have he : 1 + Nat.log 2 n + 1 ≤ 1 + Nat.log 2 (2*n) := TestBudget.logarithmic.double n hn
      unfold height
      omega
    have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)) positive
    unfold budget
    omega

variable {X T : Type*} [Fintype X] [DecidableEq X] [Group T] [Nontrivial T]
    [Group.IsPerfect T] {H : Subgroup (Perm X)}

theorem alternating_injective (hx : 5 ≤ Nat.card X) (ha : alternatingGroup X ≤ H)
    (q : H →* T) (hq : Function.Surjective q) : Function.Injective q := by
  have hn := Subgroup.Normal.of_commutator_le _ (alternatingGroup.commutator_perm_le.trans ha)
  have hs := q.normal_ker.isSubnormal.trans' hn.isSubnormal
  have hne : ¬ alternatingGroup X ≤ q.ker.map H.subtype := by
    intro h
    have hk : commutator H ≤ q.ker := by
      apply (Subgroup.map_le_map_iff_of_injective H.subtype_injective).mp
      rw [commutator_def, Subgroup.map_commutator]
      exact (Subgroup.commutator_mono le_top le_top).trans
        (alternatingGroup.commutator_perm_le.trans h)
    have he := (Subgroup.map_eq_bot_iff _).mpr hk
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective q hq,
      ← commutator_def,Group.IsPerfect.commutator_eq_top] at he
    exact top_ne_bot he
  rcases Alternating.subnormal_trichotomy hx _ hs with he | he | he
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    exact (Subgroup.map_injective H.subtype_injective) (he.trans (by rw [Subgroup.map_bot]))
  · exact False.elim (hne he.ge)
  · exact False.elim (hne (he.symm ▸ le_top))

omit [Fintype X] [DecidableEq X] [Group.IsPerfect T] in
theorem test_of_base (q : H →* T) (t : Finset X)
    (ht : t.Nonempty) (hb : ∀ g : H, (∀ x ∈ t, g.val x = x) → g = 1) :
    (action H).TestWithin q t.card := by
  obtain ⟨v,hv⟩ := exists_ne (1 : T)
  refine ⟨t,ht,le_rfl,v,fun g hg => ?_⟩
  have he := hb g fun x hx => (Perm.inv_eq_iff_eq.mp (hg x hx)).symm
  rw [he,map_one]
  exact hv.symm

universe u v

theorem double_case (T : Type v) [Group T] [Nontrivial T] [Group.IsPerfect T] :
    TestBudget.DoubleCase.{u,v} budget T := by
  classical
  intro Y _ G hp hd q hq
  have := hp.nontrivial
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  by_cases hn : Nat.card Y < 5
  · apply (test_of_base q Finset.univ Finset.univ_nonempty ?_).mono
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact (show Nat.card Y ≤ 4 by omega).trans (four_le _)
    · exact fun g hg => Subtype.ext (Perm.ext fun a => hg a (Finset.mem_univ _))
  by_cases ha : alternatingGroup Y ≤ G
  · obtain ⟨a,h⟩ := move_point hp x y
    refine (TestWithin.singleton x (q a) ?_).mono (budget_spec.positive x)
    intro g hg he
    have hfix : g.val x = x := (Perm.inv_eq_iff_eq.mp hg).symm
    rw [alternating_injective (by omega) ha q hq he, h] at hfix
    exact hxy hfix.symm
  obtain ⟨s,hs,h⟩ := small_base hd ha
  apply (test_of_base q (insert x s) (Finset.insert_nonempty _ _)
    (fun g hg => h g fun a ha' => hg _ (Finset.mem_insert_of_mem ha'))).mono
  rw [Nat.card_eq_fintype_card]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (hs.trans (baseSize_bound _)) _)

theorem point_test {G Y : Type*} [Group G] [Finite Y] {Z : Type*} [Group Z] [IsSimpleGroup Z]
    [Group.IsPerfect Z] (ρ : RightAction G Y) (p : G →* Z) (hp : Function.Surjective p)
    (hk : ρ.toPerm.ker ≤ p.ker) : ρ.TestWithin p (budget (Nat.card Y)) :=
  TestBudget.reduce_to_double budget_spec (double_case Z) ρ p hp hk

end GI.Splitting
