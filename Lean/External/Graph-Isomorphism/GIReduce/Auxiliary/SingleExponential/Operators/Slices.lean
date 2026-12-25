module

public import GIReduce.Auxiliary.SingleExponential.Operators.Masks
public import GITheory.Auxiliary.SingleExponential.Operators.Simple
public import GITheory.Group.Height.Outer.PSL2.Field

@[expose] public section

/-!
# Independent subgroups in a moving stabilizer

Intersect a part of the permutation domain with the point stabilizer
before taking its commutator subgroup. This makes the field action
trivial without separately computing a field automorphism kernel.
The projected masks need not lie in the stabilizer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open Recursion Equiv
open scoped commutatorElement

variable {G X I : Type} [Group G] [Fintype X] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts G s I) (H : Subgroup G) (d : Finset I)

abbrev slice := (p.block d).subgroupOf H

abbrev side := ⁅slice p H d,slice p H d⁆

omit [DecidableEq I] in
theorem side_le : side p H d ≤ slice p H d :=
  Subgroup.commutator_le_left _ _

omit [DecidableEq I] in
theorem field_kernel {K : Type} [Field K] [Finite K] (σ : H →* K ≃+* K) :
    side p H d ≤ σ.ker := by
  apply Subgroup.commutator_le.mpr
  intro g _ z _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact GI.Height.OuterBudget.RankTwo.field_commute _ _

theorem cross {d e : Finset I} (a : Disjoint d e) :
    ∀ g ∈ side p H d, ∀ z ∈ side p H e, g*z = z*g :=
  fun _ hg _ hz => Subtype.ext (cross_blocks p a _ (side_le p H d hg) _ (side_le p H e hz))

variable (π : G →* Perm X)

omit [DecidableEq I] [Fintype I] in
theorem derived (A : Subgroup H) (inj : Function.Injective π) :
    ⁅A,A⁆.relIndex A ≤ 2 ^ (2 * Fintype.card X) := by
  rw [← Subgroup.map_subtype_commutator,Subgroup.relIndex,Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
  exact Escape.derived_index (π.comp (H.subtype.comp A.subtype))
    (inj.comp (H.subtype_injective.comp A.subtype_injective))

variable (M : Subgroup H)

def pin := (M.map H.subtype).comap ((p.block d).subtype.comp ((p.mask d).comp H.subtype))

variable [Finite G]

theorem pin_index : (pin p H d M).index ≤ M.relIndex (slice p H d) * H.index := by
  have hm : M.map H.subtype ≤ H := Subgroup.map_subtype_le _
  have he := Subgroup.relIndex_inf_mul_relIndex (M.map H.subtype) H (p.block d)
  rw [inf_of_le_left hm,inf_comm H,← Subgroup.subgroupOf_map_subtype,
    Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective] at he
  rw [pin,Subgroup.index_comap]
  have hn : (M.map H.subtype).relIndex (p.block d) ≠ 0 :=
    Subgroup.index_ne_zero (H := (M.map H.subtype).subgroupOf (p.block d))
  refine (Subgroup.relIndex_le_of_le_right ?_ hn).trans ?_
  · rintro _ ⟨g,rfl⟩
    exact (p.mask d g.val).property
  rw [← he]
  apply Nat.mul_le_mul_left
  rw [← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero)

theorem split_index (inj : Function.Injective π) :
    (side p H d ⊔ side p H dᶜ).index ≤ (2 ^ (2 * Fintype.card X) * H.index)^2 := by
  let L := side p H d ⊔ side p H dᶜ
  have sub : pin p H d (side p H d) ⊓ pin p H dᶜ (side p H dᶜ) ≤ L := by
    rintro g ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have h : a*b = g := Subtype.ext ((congrArg₂ (· * ·) ea eb).trans (p.split_mul d g.val))
    rw [← h]
    exact Subgroup.mul_mem_sup ha hb
  have bound (r : Finset I) : (pin p H r (side p H r)).index ≤ 2 ^ (2 * Fintype.card X) * H.index :=
    (pin_index p H r _).trans (Nat.mul_le_mul_right _ (derived H π (slice p H r) inj))
  rw [pow_two]
  exact (Subgroup.index_antitone sub).trans
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (bound d) (bound dᶜ)))

theorem all_index (inj : Function.Injective π)
    (h : ∀ i, ⁅side p H {i},side p H {i}⁆ ≤ M) :
    M.index ≤ (2 ^ (4 * Fintype.card X) * H.index) ^ Fintype.card I := by
  have sub : (⨅ i, pin p H {i} M) ≤ M := by
    intro g hg
    suffices g.val ∈ M.map H.subtype from (Subgroup.mem_map_iff_mem H.subtype_injective).mp this
    exact all_masks p g.val fun i => iInf_le (fun i => pin p H {i} M) i hg
  refine (Subgroup.index_antitone sub).trans ((Subgroup.index_iInf_le _).trans ?_)
  rw [← Finset.card_univ (α := I),← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ => (pin_index p H {i} M).trans (Nat.mul_le_mul_right _ ?_)
  let A := slice p H {i}
  let B := side p H {i}
  have h₁ : ⁅B,B⁆ ≤ B := Subgroup.commutator_le_left _ _
  have h₂ : B ≤ A := side_le _ _ _
  have hd : ⁅B,B⁆.relIndex A ≠ 0 :=
    Subgroup.index_ne_zero (H := ⁅B,B⁆.subgroupOf A)
  refine (Subgroup.relIndex_le_of_le_left (h i) hd).trans ?_
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ h₁ h₂]
  refine (Nat.mul_le_mul (derived H π B inj) (derived H π A inj)).trans_eq ?_
  rw [← pow_add,← Nat.add_mul]

end GI.Auxiliary.SingleExponential.Operators.Centers
