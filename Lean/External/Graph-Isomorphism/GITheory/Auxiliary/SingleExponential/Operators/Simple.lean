module

public import GITheory.Auxiliary.SingleExponential.Operators.Intertwiner
public import GITheory.Auxiliary.SingleExponential.Forest.Short
public import GITheory.Group.Abelian.Permutation
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Finding a small orbit in a simple algebra

Commutators of short permutations play the role of the short inner
automorphisms. This avoids a field kernel computation. Every such
commutator is inner, its conjugates have the same short description,
and they generate the derived subgroup of the short group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module Forest Equiv
open scoped commutatorElement

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Perm X) (hinj : Function.Injective π)

omit [DecidableEq X] in
theorem derived_index (hinj : Function.Injective π) :
    (commutator G).index ≤ 2 ^ (2 * Fintype.card X) := by
  let _ := Finite.of_injective π hinj
  open scoped IsMulCommutative in
    have h := abelianOrder.quotient (commutator G)
    rw [abelianOrder.of_solvable (G ⧸ commutator G)] at h
    have hb := abelianOrder.faithful π hinj
    rw [Subgroup.index_eq_card]
    refine (Nat.le_mul_of_pos_left _ (abelianOrder.pos (commutator G))).trans ?_
    rw [← h, pow_mul]
    apply hb.trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem short_derived_index (hinj : Function.Injective π) :
    ⁅shortGroup π,shortGroup π⁆.index ≤ 2 ^ (244 * Fintype.card X) := by
  rw [← Subgroup.map_subtype_commutator,Subgroup.index_map_subtype]
  refine (Nat.mul_le_mul (derived_index (π.comp (shortGroup π).subtype)
    (hinj.comp (shortGroup π).subtype_injective)) (short_index π hinj)).trans_eq ?_
  rw [← pow_add,← Nat.add_mul]

private theorem generated [Finite G] (K : Subgroup G)
    (h : ∀ a b, Short π a → Short π b → ⁅a,b⁆ ∈ K) :
    ⁅shortGroup π,shortGroup π⁆ ≤ K := by
  classical
  let _ := Fintype.ofFinite G
  let l := (Finset.univ.filter (Short π)).toList
  have mem (g : G) : g ∈ l ↔ Short π g := by simp [l]
  have top : listGroup l = shortGroup π := by simp [listGroup,shortGroup,mem]
  have _ : (listGroup l).Normal := top.symm ▸ inferInstanceAs (shortGroup π).Normal
  rw [← top,← NormalList.commutators_generate,Subgroup.normalClosure,Subgroup.closure_le]
  intro z hz
  obtain ⟨x,hx,he⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp (show x ∈ NormalList.commutators l l from hx)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨t,rfl⟩ := isConj_iff.mp he
  change MulAut.conj t ⁅a,b⁆ ∈ K
  rw [map_commutatorElement]
  exact h _ _ (((mem a).mp ha).conj t) (((mem b).mp hb).conj t)

variable {F A : Type} [Field F] [Ring A] [Algebra F A] [Finite A] [IsSimpleRing A]
    (ρ : G →* A ≃ₐ[F] A) (J : Subalgebra F A) {z : A}

include hinj

omit [DecidableEq X] in
theorem central_rank (hz : z ∈ inter ρ 1) :
    finrank F (orbit ρ z) ≤ 2 ^ (2 * Fintype.card X) := by
  let _ := Finite.of_injective π hinj
  have hc : commutator G ≤ controlled ρ ⊤ := by
    rw [commutator_eq_closure,Subgroup.closure_le]
    rintro _ ⟨s,t,rfl⟩
    exact controlled_of_inter _ _ (by simp)
  have hr : finrank F (orbit (ρ.comp (commutator G).subtype) z) ≤ 1 := by
    rw [← Nat.card_unique (α := Unit)]
    apply rank_range _ _ (fun _ : Unit => z)
    intro g
    obtain ⟨u,_,hu⟩ := hc g.property
    refine Submodule.subset_span ⟨(),?_⟩
    change z = ρ g.val z
    rw [hu,(inter_one ρ).mp hz,mul_assoc,Units.mul_inv,mul_one]
  exact (restrict ρ z _).trans ((Nat.mul_le_mul (derived_index π hinj) hr).trans_eq (mul_one _))

theorem short_rank (hc : inter ρ 1 ≤ J.toSubmodule) {a b : G}
    (ha : Short π a) (hb : Short π b) (hz : z ∈ inter ρ ⁅a,b⁆) :
    finrank F (orbit ρ z) ≤ 2 ^ (20 * Fintype.card X) * finrank F J := by
  let _ := Finite.of_injective π hinj
  let S := {g // Short π g}
  let V := fun p : S × S => inter ρ ⁅p.1.val,p.2.val⁆
  have h (g : G) : ∃ p, ρ g z ∈ V p := by
    have hv := inter_conj ρ hz g
    rw [map_commutatorElement] at hv
    exact ⟨(⟨_,ha.conj g⟩,⟨_,hb.conj g⟩),hv⟩
  apply (cover ρ z V h fun p => inter_rank ρ J hc p.1.val p.2.val).trans
  apply Nat.mul_le_mul_right
  rw [Nat.card_prod]
  refine (Nat.mul_le_mul (short_count π hinj) (short_count π hinj)).trans_eq ?_
  rw [← pow_add,← Nat.add_mul]

theorem controlled_rank (h : ∀ a b, Short π a → Short π b → inter ρ ⁅a,b⁆ ≤ J.toSubmodule)
    (z : A) : finrank F (orbit ρ z) ≤ 2 ^ (244 * Fintype.card X) * finrank F J ^ 2 := by
  let _ := Finite.of_injective π hinj
  have hc := generated π (controlled ρ J) fun a b ha hb =>
    controlled_of_inter ρ J (h a b ha hb)
  refine (restrict ρ z _).trans (Nat.mul_le_mul (short_derived_index π hinj) ?_)
  apply bimodule _ _ J
  intro g
  obtain ⟨u,hu,he⟩ := hc g.property
  exact ⟨⟨_,hu⟩,⟨_,Projection.inverse_mem J hu⟩,he z⟩

/-- A space exposed by one of the linear tests. -/
def trial (U : Submodule F A) : Prop :=
  U = ⊤ ∨ ∃ a b, Short π a ∧ Short π b ∧ U = inter ρ ⁅a,b⁆

theorem simple (hp : J ≠ ⊤) :
    ∃ U, trial π ρ U ∧ ¬ U ≤ J.toSubmodule ∧
      ∀ z ∈ U, finrank F (orbit ρ z) ≤ 2 ^ (244 * Fintype.card X) * finrank F J ^ 2 := by
  have one : 1 ≤ finrank F J := Module.finrank_pos
  have bound (m : ℕ) (hm : m ≤ 244) :
      2 ^ (m * Fintype.card X) ≤ 2 ^ (244 * Fintype.card X) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hm)
  by_cases hc : inter ρ 1 ≤ J.toSubmodule
  · by_cases h : ∀ a b, Short π a → Short π b → inter ρ ⁅a,b⁆ ≤ J.toSubmodule
    · refine ⟨⊤,Or.inl rfl,fun e => hp (top_unique e),fun z _ => controlled_rank π hinj ρ J h z⟩
    push Not at h
    obtain ⟨a,b,ha,hb,hn⟩ := h
    exact ⟨_,Or.inr ⟨a,b,ha,hb,rfl⟩,hn,fun _ hz => (short_rank π hinj ρ J hc ha hb hz).trans
      (Nat.mul_le_mul (bound _ (by decide)) (Nat.le_self_pow (by decide) _))⟩
  have h1 : Short π 1 := by simp [Short]
  refine ⟨_,Or.inr ⟨1,1,h1,h1,by simp⟩,hc,fun z hz => ?_⟩
  exact (central_rank π hinj ρ hz).trans
    ((bound _ (by decide)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos one)))

end GI.Auxiliary.SingleExponential.Operators.Escape
