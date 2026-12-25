module

public import GITheory.Group.Abelian.Permutation
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# Abelian composition factors of almost simple groups

The largest abelian-factor product of a subgroup of Out(T) is the
order of a largest solvable subgroup of Out(T). Every subgroup of
Aut(T) containing the inner automorphisms has abelian-factor product
at most this number. No solvability of Out(T) itself is required.
-/

namespace GI.Simple

variable {T : Type*} [Group T] [Finite T]

open scoped Classical in
noncomputable def outerMax (T : Type*) [Group T] [Finite T] : ℕ :=
  let _ := Fintype.ofFinite (Subgroup (Outer T))
  Finset.univ.sup (fun K : Subgroup (Outer T) => abelianOrder K)

theorem le_outerMax (K : Subgroup (Outer T)) : abelianOrder K ≤ outerMax T := by
  let _ := Fintype.ofFinite (Subgroup (Outer T))
  exact Finset.le_sup (f := fun L : Subgroup (Outer T) => abelianOrder L)
    (Finset.mem_univ K)

theorem outerMax_le {b : ℕ} (hb : ∀ K : Subgroup (Outer T), Group.IsSolvable K → Nat.card K ≤ b) :
    outerMax T ≤ b := by
  let _ := Fintype.ofFinite (Subgroup (Outer T))
  apply Finset.sup_le
  intro K _
  obtain ⟨L,hs,hL⟩ := abelianOrder.exists_solvable K
  have hs' : Group.IsSolvable (L.map K.subtype) :=
    Group.isSolvable_of_surjective (K.subtype.subgroupMap_surjective L)
  have hc := hb _ hs'
  rw [Subgroup.card_map_of_injective K.subtype_injective] at hc
  exact hL.trans hc

theorem outerMax_order (T : Type*) [Group T] [Finite T] : outerMax T ≤ Nat.card (Outer T) :=
  outerMax_le fun K _ => K.card_le_card_group

variable [IsSimpleGroup T] [Group.IsPerfect T]

omit [Finite T] in
theorem conj_injective : Function.Injective (MulAut.conj (G := T)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  rw [← center_bot (T := T)]
  apply Subgroup.mem_center_iff.mpr
  intro y
  have he : x * y * x⁻¹ = y :=
    congrArg (fun e : MulAut T => e y) (MonoidHom.mem_ker.mp hx)
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

theorem inner_product (T : Type*) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    abelianOrder (inner T) = 1 := by
  rw [inner,← abelianOrder.of_injective _ conj_injective]
  exact abelianOrder.of_simple T (fun h =>
    top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans ((commutator_eq_bot_iff T).mpr h)))

theorem almost_simple (P : Subgroup (MulAut T)) (hp : inner T ≤ P) :
    abelianOrder P ≤ outerMax T := by
  let p := (QuotientGroup.mk' (inner T)).comp P.subtype
  have he : p.ker = (inner T).subgroupOf P := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  rw [abelianOrder.kernel p,he,abelianOrder.congr (Subgroup.subgroupOfEquivOfLe hp),
    inner_product,one_mul]
  exact le_outerMax _

end GI.Simple
