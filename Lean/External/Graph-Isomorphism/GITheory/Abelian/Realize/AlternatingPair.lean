module

public import GITheory.Group.Cover
public import GITheory.Table.Label.Decode
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section

/-!
# Two-generator certificates for the two small alternating actions

Use the cycle on the first seven letters and a three-cycle. The action
on seven letters has prime degree. In degree eight the long cycle is
transitive away from its fixed letter, and the short cycle moves that
letter. Jordan's theorem then certifies both generating pairs.
-/

namespace GI.Abelian.Realize.SmallAlt

open Equiv GI.Tables.Label.Decode MulAction

variable {v : ℕ}

def longSeven : Alt 7 := cycle 0 6 5 * cycle 0 4 3 * cycle 0 2 1

def longEight : Alt 8 := cycle 0 6 5 * cycle 0 4 3 * cycle 0 2 1

def shortSeven : Alt 7 := cycle 0 2 1

def shortEight : Alt 8 := cycle 7 1 0

theorem stepSeven : ∀ i : Fin 7, i.val < 6 → (longSeven.val i).val = i.val + 1 := by
  decide

theorem stepEight : ∀ i : Fin 8, i.val < 6 → (longEight.val i).val = i.val + 1 := by
  decide

theorem fixedEight : longEight.val 7 = 7 := by decide

theorem movedEight : shortEight.val 7 = 0 := by decide

theorem powers {n : ℕ} (a : Perm (Fin (n+1))) (step : ∀ i, i.val < 6 → (a i).val = i.val + 1)
    (i : Fin (n+1)) (hi : i.val < 7) : (a ^ i.val) 0 = i := by
  suffices ∀ k : ℕ, k < 7 → ((a ^ k) 0).val = k from Fin.ext (this _ hi)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (by omega)
    rw [pow_succ',Perm.mul_apply,step _ (by omega),he]

def generated (a b : Alt v) : Subgroup (Perm (Fin v)) :=
  (listGroup [a,b]).map (Alt v).subtype

theorem first (a b : Alt v) : a.val ∈ generated a b :=
  ⟨a,Subgroup.subset_closure List.mem_cons_self,rfl⟩

theorem second (a b : Alt v) : b.val ∈ generated a b :=
  ⟨b,Subgroup.subset_closure (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩

theorem seven_primitive : IsPreprimitive (generated longSeven shortSeven) (Fin 7) := by
  have : IsPretransitive (generated longSeven shortSeven) (Fin 7) := by
    apply (isPretransitive_iff_base (0 : Fin 7)).mpr
    intro i
    exact ⟨⟨_,Subgroup.pow_mem _ (first _ _) i.val⟩,powers _ stepSeven i i.isLt⟩
  apply IsPreprimitive.of_prime_card
  rw [Nat.card_fin]
  decide

theorem eight_orbit (i : Fin 8) (hi : i ≠ 7) :
    ∃ u : generated longEight shortEight, u • (7 : Fin 8) = 7 ∧ u • (0 : Fin 8) = i := by
  let a : generated longEight shortEight := ⟨_,first _ _⟩
  have hf : a • (7 : Fin 8) = 7 := fixedEight
  have h (k : ℕ) : (a ^ k) • (7 : Fin 8) = 7 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,ih,hf]
  exact ⟨a ^ i.val,h _,powers _ stepEight i (by omega)⟩

theorem eight_transitive : IsPretransitive (generated longEight shortEight) (Fin 8) := by
  apply (isPretransitive_iff_base (7 : Fin 8)).mpr
  intro i
  by_cases hi : i = 7
  · exact ⟨1,by rw [one_smul,hi]⟩
  obtain ⟨u,_,hu⟩ := eight_orbit i hi
  let b : generated longEight shortEight := ⟨_,second _ _⟩
  have hb : b • (7 : Fin 8) = 0 := movedEight
  exact ⟨u * b,by rw [mul_smul,hb,hu]⟩

theorem eight_pair (i j : Fin 8) (hij : i ≠ j) :
    ∃ u : generated longEight shortEight, u • (7 : Fin 8) = i ∧ u • (0 : Fin 8) = j := by
  obtain ⟨u,hu⟩ := (isPretransitive_iff_base (7 : Fin 8)).mp eight_transitive i
  have hn : u⁻¹ • j ≠ 7 := fun he => hij (hu.symm.trans ((inv_smul_eq_iff.mp he).symm))
  obtain ⟨g,hg,hg'⟩ := eight_orbit _ hn
  exact ⟨u * g,by rw [mul_smul,hg,hu],by rw [mul_smul,hg',smul_inv_smul]⟩

theorem eight_primitive : IsPreprimitive (generated longEight shortEight) (Fin 8) := by
  apply isPreprimitive_of_is_two_pretransitive
  apply is_two_pretransitive_iff.mpr
  intro i j x y h h'
  obtain ⟨u,rfl,rfl⟩ := eight_pair i j h
  obtain ⟨v,rfl,rfl⟩ := eight_pair x y h'
  exact ⟨v * u⁻¹,by rw [mul_smul,inv_smul_smul],by rw [mul_smul,inv_smul_smul]⟩

theorem top (a b : Alt v) (hp : IsPreprimitive (generated a b) (Fin v))
    (ht : b.val.IsThreeCycle) : listGroup [a,b] = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨h,hh,he⟩ :=
    Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp ht (second a b) g.property
  exact (Subtype.ext he : h = g) ▸ hh

theorem seven_top : listGroup [longSeven,shortSeven] = ⊤ := by
  apply top _ _ seven_primitive
  exact Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

theorem eight_top : listGroup [longEight,shortEight] = ⊤ := by
  apply top _ _ eight_primitive
  exact Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

end GI.Abelian.Realize.SmallAlt
