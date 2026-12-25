module

public import GITheory.Group.Height.Outer.Opposite.Basic

@[expose] public section

/-!
# Correcting the ordered pair by inner automorphisms

The first subgroup can always be restored by Sylow conjugacy. A
transitivity statement on disjoint Sylows then restores the second.
The simultaneous orbit version also works without a choice of order.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] {U V : Subgroup G} {p : ℕ}

theorem correct_pair {a : MulAut G} {t : G}
    (hu : U.map a.toMonoidHom = turn U t) (hv : V.map a.toMonoidHom = turn V t) :
    MulAut.conj t⁻¹ * a ∈ pair U V := by
  change a • U = MulAut.conj t • U at hu
  change a • V = MulAut.conj t • V at hv
  change (MulAut.conj t⁻¹ * a) • U = U ∧ (MulAut.conj t⁻¹ * a) • V = V
  rw [map_inv,mul_smul,mul_smul,hu,hv,inv_smul_smul,inv_smul_smul]
  exact ⟨rfl,rfl⟩

theorem normalize_orbit (P Q : Sylow p G) (dis : Disjoint P.toSubgroup Q.toSubgroup)
    (orbit : ∀ A B : Sylow p G, Disjoint A.toSubgroup B.toSubgroup →
      ∃ t : G, A.toSubgroup = turn P.toSubgroup t ∧ B.toSubgroup = turn Q.toSubgroup t)
    (a : MulAut G) :
    ∃ t : G, MulAut.conj t * a ∈ pair P.toSubgroup Q.toSubgroup := by
  obtain ⟨t,hu,hv⟩ := orbit (a • P) (a • Q) (Subgroup.disjoint_map a.injective dis)
  exact ⟨t⁻¹,correct_pair hu hv⟩

variable [Finite G] [Fact p.Prime]

theorem normalize (hU : ∃ S : Sylow p G, S.toSubgroup = U)
    (adjust : ∀ b : MulAut G, U.map b.toMonoidHom = U →
      ∃ t ∈ normalizer U, V.map b.toMonoidHom = turn V t)
    (a : MulAut G) : ∃ t : G, MulAut.conj t * a ∈ pair U V := by
  obtain ⟨S,rfl⟩ := hU
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (a • S) S
  let b := MulAut.conj g * a
  have hu : S.toSubgroup.map b.toMonoidHom = S.toSubgroup := by
    change (MulAut.conj g * a) • S.toSubgroup = S.toSubgroup
    rw [mul_smul]
    exact congrArg Sylow.toSubgroup hg
  obtain ⟨t,ht,hv⟩ := adjust b hu
  refine ⟨t⁻¹*g,?_⟩
  rw [map_mul,mul_assoc]
  exact correct_pair (hu.trans (mem_normalizer_iff_map_conj_eq.mp ht).symm) hv

theorem normalize_disjoint (P Q : Sylow p G) (dis : Disjoint P.toSubgroup Q.toSubgroup)
    (orbit : ∀ R : Sylow p G, Disjoint P.toSubgroup R.toSubgroup →
      ∃ u ∈ P.toSubgroup, R.toSubgroup = turn Q.toSubgroup u)
    (a : MulAut G) : ∃ t : G, MulAut.conj t * a ∈ pair P.toSubgroup Q.toSubgroup := by
  apply normalize (p := p) ⟨P,rfl⟩ _ a
  intro b hb
  have h : Disjoint (P.toSubgroup.map b.toMonoidHom) (Q.toSubgroup.map b.toMonoidHom) :=
    Subgroup.disjoint_map b.injective dis
  rw [hb] at h
  obtain ⟨u,hu,e⟩ := orbit (b • Q) h
  exact ⟨u,P.toSubgroup.le_normalizer hu,e⟩

end GI.Height.OuterBudget.Opposite
