module

public import GITheory.Group.Affine.Summands.Representation

@[expose] public section

/-!
# The image on one cluster is no larger than the local affine group
-/

namespace GI.Affine.Chart

open GI.Linear GI.Tables
open scoped GI.Linear

private theorem image_bound {A B X : Type*} [Group A] [Group B] [Finite X] (p : A →* B)
    (f : A → X) (he : ∀ a b, f a = f b → p a = p b) : Nat.card p.range ≤ Nat.card X := by
  let e := Function.surjInv p.rangeRestrict_surjective
  have hp (x : p.range) : p (e x) = x.val :=
    congrArg Subtype.val (Function.surjInv_eq p.rangeRestrict_surjective x)
  apply Nat.card_le_card_of_injective (fun x => f (e x))
  intro x y h
  exact Subtype.ext ((hp x).symm.trans ((he _ _ h).trans (hp y)))

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
    {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ} (A : Chart G H) (B : Blocks H t) (i : Fin t)

theorem fixes (g : (A.outer B).stabilizer i) : A.linear g.val ∈ B.fixer i := by
  have he : (B.perm (A.linear g.val))⁻¹ i = i := g.property
  exact (Equiv.Perm.inv_eq_iff_eq.mp he).symm

noncomputable def localData (g : (A.outer B).stabilizer i) :
    B.space i × (B.restrict i).range :=
  ⟨B.project i (A.shift g.val),(B.restrict i).rangeRestrict ⟨_,A.fixes B i g⟩⟩

variable {B} (E : B.Explicit)

theorem determines (g h : (A.outer B).stabilizer i)
    (hd : A.localData B i g = A.localData B i h) (x : B.Tagged) (hx : x.fst = i) :
    A.move E g.val x = A.move E h.val x := by
  obtain ⟨j,y⟩ := x
  change j = i at hx
  subst j
  have hg : B.perm (A.linear g.val) i = i := A.fixes B i g
  have hh : B.perm (A.linear h.val) i = i := A.fixes B i h
  apply B.tagged_ext
  · exact hg.trans hh.symm
  have he₁ : B.project i (A.shift g.val) = B.project i (A.shift h.val) := congrArg Prod.fst hd
  have he₂ : (A.linear g.val).val y.val = (A.linear h.val).val y.val :=
    congrArg (fun a : B.space i × (B.restrict i).range => (a.snd.val y).val) hd
  rw [A.second,A.second]
  exact congrArg₂ (· + ·) ((congrArg (fun j => (B.project j (A.shift g.val)).val) hg).trans
    ((congrArg Subtype.val he₁).trans
      (congrArg (fun j => (B.project j (A.shift h.val)).val) hh.symm))) he₂

variable [DecidableEq V]

theorem child_equiv (g : (A.outer B).stabilizer i) (j : ((A.layer E).children i).Index) :
    (A.roster E).atRow (((A.layer E).children i).atRow
      ((((A.layer E).children i).action.toPerm g) j)) =
      A.move E g.val ((A.roster E).atRow (((A.layer E).children i).atRow j)) := by
  let D := (A.layer E).children i
  change (A.roster E).atRow (D.atRow (D.action.act j g⁻¹)) = _
  rw [D.equivariant,RightAction.comap_act,Subgroup.subtype_apply,Subgroup.coe_inv,
    Roster.equivariant]
  change A.move E g.val⁻¹⁻¹ _ = _
  rw [inv_inv]

theorem child_order [Finite V] :
    Nat.card ((A.layer E).children i).action.toPerm.range ≤
      Nat.card (B.space i) * Nat.card (B.restrict i).range := by
  rw [← Nat.card_prod]
  apply image_bound _ (A.localData B i)
  intro g h he
  apply Equiv.ext
  intro j
  apply ((A.layer E).children i).injective
  apply (A.roster E).injective
  rw [A.child_equiv,A.child_equiv]
  exact A.determines i E g h he _ ((A.layer E).parent_at i j)

theorem bounded [Finite V] {d c : ℕ} (ht : 1 ≤ t) (he : B.Small ((Scales.mk d).P^c)) :
    (A.representation E ht).Bounded (Nat.card V) d (max 2 c) := by
  refine ⟨A.degree E ht,B.clusters,?_⟩
  intro j
  have hv : Nat.card (B.space j) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ (B.space j).injective_subtype
  refine (A.child_order j E).trans ((Nat.mul_le_mul_left _ (he j)).trans ?_)
  rw [← mul_assoc,mul_comm,← pow_two]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_right _ _))
    ((Nat.pow_le_pow_left hv 2).trans (Nat.pow_le_pow_right Nat.card_pos (le_max_left _ _)))

end GI.Affine.Chart
