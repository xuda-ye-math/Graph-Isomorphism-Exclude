module

public import GITheory.Abelian.Realize.AlternatingPair

@[expose] public section

/-!
# Normalizing the first generator of a small alternating chart

Every element of order seven in degree seven or eight is a single
cycle. Permutation conjugacy is sufficient here, including conjugacy
by odd permutations. This lets the search fix the first element of
order seven in the input enumeration.
-/

namespace GI.Abelian.Realize.SmallAlt

open Equiv GI.Tables.Label.Decode

private theorem power_fix {X : Type} {g : Perm X} {x : X} (h : (g ^ 7) x = x)
    (k : ℕ) : (g ^ 7) ((g ^ k) x) = (g ^ k) x := by
  rw [← Perm.mul_apply,← pow_add,Nat.add_comm,pow_add,Perm.mul_apply,h]

theorem seven_order : orderOf longSeven = 7 := by
  have h0 : (longSeven.val ^ 7) 0 = 0 := by
    rw [pow_succ' _ 6,Perm.mul_apply]
    have h : (longSeven.val ^ 6) 0 = 6 := powers _ stepSeven 6 (by decide)
    rw [h]
    decide
  rw [← Subgroup.orderOf_coe]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Perm.ext
    intro i
    exact (powers _ stepSeven i i.isLt) ▸ power_fix h0 i.val
  intro he
  have hf := congrArg (fun u : Perm (Fin 7) => u 0) he
  exact (by decide : longSeven.val 0 ≠ 0) hf

theorem eight_order : orderOf longEight = 7 := by
  have h0 : (longEight.val ^ 7) 0 = 0 := by
    rw [pow_succ' _ 6,Perm.mul_apply]
    have h : (longEight.val ^ 6) 0 = 6 := powers _ stepEight 6 (by decide)
    rw [h]
    decide
  rw [← Subgroup.orderOf_coe]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Perm.ext
    intro i
    by_cases hi : i = 7
    · have he (k : ℕ) : (longEight.val ^ k) 7 = 7 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ',Perm.mul_apply,ih,fixedEight]
      subst i
      exact he _
    exact (powers _ stepEight i (by omega)) ▸ power_fix h0 i.val
  intro he
  have hf := congrArg (fun u : Perm (Fin 8) => u 0) he
  exact (by decide : longEight.val 0 ≠ 0) hf

structure Plan (v : ℕ) where
  lower : 7 ≤ v
  upper : v ≤ 8
  a : Alt v
  b : Alt v
  long : orderOf a = 7
  short : orderOf b = 3
  top : listGroup [a,b] = ⊤

def seven : Plan 7 where
  lower := le_rfl
  upper := by decide
  a := longSeven
  b := shortSeven
  long := seven_order
  short := by
    rw [← Subgroup.orderOf_coe]
    exact (Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).orderOf
  top := seven_top

def eight : Plan 8 where
  lower := by decide
  upper := le_rfl
  a := longEight
  b := shortEight
  long := eight_order
  short := by
    rw [← Subgroup.orderOf_coe]
    exact (Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).orderOf
  top := eight_top

variable {v : ℕ} (c : Plan v)

include c

theorem Plan.card : Nat.card (Alt v) = v.factorial / 2 := by
  have h := c.lower
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have he := two_mul_nat_card_alternatingGroup (α := Fin v)
  rw [Nat.card_perm,Nat.card_fin] at he
  rw [← he,Nat.mul_div_cancel_left _ (by decide)]

theorem Plan.limit : v.factorial / 2 ≤ 20160 :=
  Nat.div_le_div_right (Nat.factorial_le c.upper)

theorem Plan.cycle {g : Alt v} (hg : orderOf g = 7) : g.val.IsCycle := by
  have hc := c.upper
  apply Perm.isCycle_of_prime_order'
  · rw [Subgroup.orderOf_coe,hg]
    decide
  rw [Fintype.card_fin,Subgroup.orderOf_coe,hg]
  omega

theorem Plan.normalize {T : Type} [Group T] (e : T ≃* Alt v) {x : T} (hx : orderOf x = 7) :
    ∃ f : T ≃* Alt v, f x = c.a := by
  have hg := (e.orderOf_eq x).trans hx
  have ht := c.cycle hg
  have ha := c.cycle c.long
  have he : (e x).val.support.card = c.a.val.support.card := by
    rw [← ht.orderOf,← ha.orderOf,Subgroup.orderOf_coe,Subgroup.orderOf_coe,hg,c.long]
  obtain ⟨u,hu⟩ := isConj_iff.mp (ht.isConj ha he)
  refine ⟨e.trans (MulAut.conjNormal u),Subtype.ext ?_⟩
  rw [MulEquiv.trans_apply,MulAut.conjNormal_apply]
  exact hu

end GI.Abelian.Realize.SmallAlt
