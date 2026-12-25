module

public import GITheory.Group.Affine.Automorphisms
public import GITheory.Group.Abelian.Subdirect
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Elementary order estimate for solvable primitive groups

A regular abelian normal subgroup has order n equal to the degree.
The conjugation quotient embeds in its automorphism group, determined
by the images of at most floor(log₂ n) generators. This already gives
the bound 4^(n-1).
-/

namespace GI

theorem automorphism_count (G : Type*) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ Nat.card G ^ Nat.log 2 (Nat.card G) := by
  obtain ⟨s,hs,hl⟩ := RightAction.exists_short_generators G
  let f := fun (e : MulAut G) (i : Fin s.length) => e (s.get i)
  have hi : Function.Injective f := by
    intro e g he
    have h : Set.EqOn e.toMonoidHom g.toMonoidHom {x | x ∈ s} := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact congrFun he i
    have hu := MonoidHom.eqOn_closure h
    rw [show Subgroup.closure {x | x ∈ s} = ⊤ from hs] at hu
    exact MulEquiv.ext fun x => hu (Subgroup.mem_top x)
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_fun,Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.le_log_of_pow_le (by decide) hl)

private theorem quadratic_log {m : ℕ} (hm : 4 ≤ m) :
    (m+1)^2 + 2 ≤ 2 * 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ 2]
    nlinarith

theorem affine_exponential (n : ℕ) : n^(Nat.log 2 n + 1) ≤ 4^(n-1) := by
  by_cases hn : n < 16
  · interval_cases n <;> decide
  let m := Nat.log 2 n
  have hm : 4 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have hq := quadratic_log hm
  have hpow : 2^m ≤ n := Nat.pow_log_le_self _ (by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _).trans ?_
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change (m+1)*(m+1) ≤ 2 * (n-1)
  rw [← pow_two]
  omega


namespace RightAction.Primitive

theorem solvable_order {G X : Type*} [Group G] [Finite G] [Finite X]
    [Group.IsSolvable G] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) : Nat.card G ≤ 4^(Nat.card X - 1) := by
  rcases subsingleton_or_nontrivial G with ht | hn
  · rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have := hm.abelian_of_solvable
  refine (Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
    (h.affine_dvd hf hm.nontrivial)).trans ?_
  refine (Nat.mul_le_mul_right _ (automorphism_count M)).trans ?_
  rw [← pow_succ,h.abelian_card hf hm.nontrivial]
  exact affine_exponential _

end RightAction.Primitive

end GI
