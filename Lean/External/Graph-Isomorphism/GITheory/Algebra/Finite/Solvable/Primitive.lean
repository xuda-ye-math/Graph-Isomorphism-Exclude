module

public import GITheory.Algebra.Finite.Solvable.Scalars
public import GITheory.Algebra.Finite.Solvable.Centralizer

@[expose] public section

/-!
# A polynomial-index abelian subgroup in the primitive case

Starting with a maximal abelian normal subgroup A, adjoin chief layers
centralizing all earlier layers. Different layers only meet in A. Thus
their orders modulo A multiply to the order of the final central quotient,
which is bounded by the square of the representation dimension.
-/

namespace GI.FiniteAlgebra.Solvable

open Subgroup GI.Linear
open scoped GI.Linear

variable {G : Type*} [Group G] {A : Subgroup G}

def MaxAbelian (A : Subgroup G) : Prop :=
  ∀ N : Subgroup G, N.Normal → IsMulCommutative N → A ≤ N → N ≤ A

theorem exists_maximal (G : Type*) [Group G] [Finite G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ MaxAbelian A := by
  let s := {A : Subgroup G | A.Normal ∧ IsMulCommutative A}
  obtain ⟨A,⟨hn,hc⟩,hm⟩ := (Set.toFinite s).exists_maximal
    ⟨⊥,inferInstance,inferInstance⟩
  exact ⟨A,hn,hc,fun _ hu hc' => hm ⟨hu,hc'⟩⟩

theorem MaxAbelian.inter (h : MaxAbelian A) {N : Subgroup G} [N.Normal]
    (ha : A ≤ N) (hc : A ≤ centralizer (N : Set G)) :
    N ⊓ centralizer (N : Set G) ≤ A :=
  h _ inferInstance (le_centralizer_iff_isMulCommutative.mp
    (inf_le_right.trans (centralizer_le inf_le_left))) (le_inf ha hc)

theorem MaxAbelian.center (h : MaxAbelian A) {N : Subgroup G} [N.Normal]
    (ha : A ≤ N) (hc : A ≤ centralizer (N : Set G)) :
    Subgroup.center N = A.subgroupOf N := by
  ext n
  rw [mem_center_iff,mem_subgroupOf]
  refine ⟨fun hn => h.inter ha hc ⟨n.property,mem_centralizer_iff.mpr ?_⟩,?_⟩
  · exact fun b hb => congrArg Subtype.val (hn ⟨b,hb⟩)
  · exact fun h' b => Subtype.ext (mem_centralizer_iff.mp (hc h') _ b.property)

variable [Finite G] [Group.IsSolvable G] [A.Normal] [IsMulCommutative A]
    {R : Type*} [CommRing R] [IsDomain R]

theorem MaxAbelian.build (h : MaxAbelian A) (φ : A →* R) (hi : Function.Injective φ) :
    ∃ E : Subgroup G, E.Normal ∧ Core A E ∧
      A.index ≤ (centralizer (A : Set G)).index * (A.relIndex E)^14 := by
  let s := {E : Subgroup G | E.Normal ∧ A ≤ E ∧ A ≤ centralizer (E : Set G) ∧ ⁅E,E⁆ ≤ A ∧
    (centralizer (E : Set G)).index ≤ (centralizer (A : Set G)).index * (A.relIndex E)^14}
  have hc : A ≤ centralizer (A : Set G) := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hi' : A ∈ s := ⟨inferInstance,le_rfl,hc,commutator_le_left _ _,by
    rw [relIndex_eq_one.mpr le_rfl,one_pow,mul_one]⟩
  obtain ⟨E,⟨hn,ha,he,h₂,h₃⟩,hmax⟩ := (Set.toFinite s).exists_maximal ⟨A,hi'⟩
  suffices h₄ : centralizer (E : Set G) ≤ A from
    ⟨E,hn,⟨ha,he,h₂,inf_le_right.trans h₄,fun _ _ hd _ => hd.trans h₄⟩,
      (index_antitone h₄).trans h₃⟩
  by_contra hn'
  obtain ⟨N,hN,hcN,step⟩ := choose_section (lt_of_le_not_ge he hn')
  have hc' := le_centralizer_iff.mp hcN
  have hz := h.center step.strict.le (ha.trans hc')
  have hm : E ⊓ N = A := le_antisymm
    ((le_inf inf_le_right (inf_le_left.trans hc')).trans (h.inter step.strict.le
      (ha.trans hc'))) (le_inf ha step.strict.le)
  have hmul : A.relIndex (E ⊔ N) = A.relIndex E * A.relIndex N := by
    rw [← relIndex_mul_relIndex _ E _ ha le_sup_left,relIndex_sup_left,
      ← inf_relIndex_right E N,hm]
  have hbound := (grow_index hz φ hi step ha).trans (Nat.mul_le_mul_right _ h₃)
  have hsup : E ⊔ N ∈ s := by
    refine ⟨inferInstance,ha.trans le_sup_left,?_,
      Core.sup_commutator h₂ (section_abelian step) hcN,?_⟩
    · exact le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp he)
        (le_centralizer_iff.mp (ha.trans hc')))
    rw [hmul,mul_pow,← mul_assoc]
    exact hbound
  have hle : N ≤ E := le_sup_right.trans (hmax hsup le_sup_left)
  exact step.strict.not_ge ((le_inf hle le_rfl).trans hm.le)

theorem primitive_index {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} [Group.IsSolvable H] (hp : Primitive H) :
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ (Module.finrank F V)^29 := by
  obtain ⟨A,hn,hc,hm⟩ := exists_maximal H
  obtain ⟨R,_,_,φ,hi⟩ := Scalar.domain A hp
  obtain ⟨E,_,core,hE⟩ := hm.build φ hi
  refine ⟨A,hn,hc,hE.trans ?_⟩
  have he : A.relIndex E ≤ (Module.finrank F V)^2 := core.degree hp
  apply (Nat.mul_le_mul (scalar_index A hp) (Nat.pow_le_pow_left he 14)).trans
  rw [← pow_mul,pow_succ' _ 28]

end GI.FiniteAlgebra.Solvable
