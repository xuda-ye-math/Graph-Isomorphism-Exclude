module

public import GITheory.Group.Height.Outer.PSU.Quotient.Inner
public import GITheory.Group.Height.Outer.PSU.Normalize.Pair

@[expose] public section

/-!
# The outer derived series of a unitary central quotient

Each outer class has a representative stabilizing the ordered root pair.
The second derived subgroup fixes the plane, the third acts by ordinary
middle isometries, and the fourth acts by inner automorphisms.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary

open GI.Simple

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {u δ : F} (hu : star u ≠ u) (hd : δ ≠ 0) (hs : star δ = -δ)

def project : pair q δ hd hs →* Outer T :=
  (QuotientGroup.mk' (inner T)).comp (pair q δ hd hs).subtype

variable [Finite F]

include hq hk hu in
theorem project_surjective : Function.Surjective (project q hd hs) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inner T) x
  obtain ⟨t,ht⟩ := normalize_roots q hq hk hu hd hs a
  refine ⟨⟨MulAut.conj t * a,ht⟩,?_⟩
  let p := QuotientGroup.mk' (inner T)
  change p (MulAut.conj t * a) = p a
  have he : p (MulAut.conj t) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
  rw [map_mul,he,one_mul]

variable (ht : ∀ a : pair q δ hd hs, (translations q).map a.val.toMonoidHom = translations q)

include hk hu ht

theorem third_fixes :
    Subgroup.derivedSeries (pair q δ hd hs) 3 ≤
      (fixesCoefficient q).comap (pair q δ hd hs).subtype := by
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rw [Subgroup.mem_comap,map_commutatorElement]
  exact (second_oriented hu q hk hd hs a ha (ht a)).commutator
    (second_oriented hu q hk hd hs b hb (ht b))

theorem third_isometric (a : pair q δ hd hs) (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 3) :
    (∃ g, ActsBy q a.val g) ∧ a.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) := by
  have ha' := Subgroup.derivedSeries_antitone _ (by decide : 2 ≤ 3) ha
  exact ⟨second_isometric hu q hk hd hs a ha' (ht a) (third_fixes q hk hu hd hs ht ha),
    (pair_derived q hk δ hd hs a ha').2.1⟩

include hq in
theorem derived_of_translations [IsSimpleGroup T] : Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (project_surjective q hq hk hu hd hs),Subgroup.map_eq_bot_iff,
    Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  obtain ⟨⟨g,hg⟩,hwa⟩ := third_isometric q hk hu hd hs ht a ha
  obtain ⟨⟨f,hf⟩,hwb⟩ := third_isometric q hk hu hd hs ht b hb
  rw [MonoidHom.mem_ker,project,MonoidHom.comp_apply,map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (hg.inner hf hq hk hu hd hs hwa hwb)

end GI.Height.OuterBudget.Unitary
