module

public import GITheory.Group.Height.Retained
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Removing unwanted simple quotients

Suppose an accepted subgroup has full preimage C on the cover, whose
denominator is A. At a chief step that detects C the upper endpoint
is the product of C and the lower endpoint B. To recover C, start with
that product and replace W by the derived group modulo A, intersected
with the kernels of the simple projections active on the commutator of
B and W. All tests are invariant under conjugation by the cover.
-/

namespace GI.Abelian.Heavy

open Subgroup Function

variable {G : Type} [Group G]

def selected (A R : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ commutator G ⊔ A ∧
    ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T),
      Surjective p → A ≤ p.ker → ¬ R ≤ p.ker → p x = 1}
  one_mem' := ⟨Subgroup.one_mem _,fun _ _ _ _ p _ _ _ => p.map_one⟩
  mul_mem' {x y} hx hy := ⟨Subgroup.mul_mem _ hx.1 hy.1,fun T _ _ _ p hp ha hr => by
    rw [map_mul,hx.2 T p hp ha hr,hy.2 T p hp ha hr,mul_one]⟩
  inv_mem' {x} hx := ⟨Subgroup.inv_mem _ hx.1,fun T _ _ _ p hp ha hr => by
    rw [map_inv,hx.2 T p hp ha hr,inv_one]⟩

theorem selected_invariant {A R : Subgroup G} (e : G ≃* G)
    (ha : A.map e.toMonoidHom = A) (hr : R.map e.toMonoidHom = R)
    {x : G} (hx : x ∈ selected A R) : e x ∈ selected A R := by
  constructor
  · have h := mem_map_of_mem e.toMonoidHom hx.1
    rw [Subgroup.map_sup,ha,map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective,
      ← commutator_def] at h
    exact h
  · intro T _ _ _ p hp hk hne
    apply hx.2 T (p.comp e.toMonoidHom) (hp.comp e.surjective)
    · exact map_le_iff_le_comap.mp (ha.le.trans hk)
    · intro h
      exact hne (hr.ge.trans (map_le_iff_le_comap.mpr h))

variable (A B W : Subgroup G)

def strip : Subgroup G :=
  (selected (A.subgroupOf W) (⁅B,W⁆.subgroupOf W)).map W.subtype

theorem mem_strip {x : W} : x.val ∈ strip A B W ↔
    x ∈ selected (A.subgroupOf W) (⁅B,W⁆.subgroupOf W) :=
  Subgroup.mem_map_iff_mem W.subtype_injective

theorem strip_le : strip A B W ≤ W := Subgroup.map_subtype_le _

theorem strip_above (h : A ≤ W) : A ≤ strip A B W := by
  intro x hx
  exact ⟨⟨x,h hx⟩,⟨(show A.subgroupOf W ≤ commutator W ⊔ A.subgroupOf W from le_sup_right) hx,
    fun _ _ _ _ _ _ hk _ => hk hx⟩,rfl⟩

theorem subgroup_conj (U : Subgroup G) [hn : U.Normal] [W.Normal] (g : G) :
    (U.subgroupOf W).map (MulAut.conjNormal g).toMonoidHom = U.subgroupOf W := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hn.conj_mem _ hx g
  · intro x hx
    refine ⟨MulAut.conjNormal g⁻¹ x,hn.conj_mem _ hx g⁻¹,?_⟩
    change MulAut.conjNormal g (MulAut.conjNormal g⁻¹ x) = x
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]

instance strip_normal [A.Normal] [B.Normal] [W.Normal] : (strip A B W).Normal where
  conj_mem := by
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨MulAut.conjNormal g x,selected_invariant _ (subgroup_conj W A g)
      (subgroup_conj W ⁅B,W⁆ g) hx,rfl⟩

end GI.Abelian.Heavy
