module

public import GITheory.Group.Semisimple.Power
public import GITheory.Group.Linear.Residual

@[expose] public section

/-!
# Conjugation on the minimal normal subgroups

A finite group with trivial solvable radical acts faithfully on the
family of its minimal normal subgroups by conjugation, including the
internal action on each subgroup. Their actions bound the abelian
factor product by a product of outer contributions.
-/

namespace GI.RadicalFree

universe u

variable {Q : Type u} [Group Q]

def minima (Q : Type u) [Group Q] : Set (Subgroup Q) :=
  {M | ∃ _ : M.Normal, MinimalNormal M}

instance (M : minima Q) : M.val.Normal := M.property.choose

theorem minimal (M : minima Q) : MinimalNormal M.val := M.property.choose_spec

structure Power (M : minima Q) where
  T : Type u
  group : Group T
  finite : Finite T
  simple : IsSimpleGroup T
  perfect : Group.IsPerfect T
  index : Type u
  indices : Fintype index
  equivalence : M.val ≃* (index → T)

attribute [instance] Power.group Power.finite Power.simple Power.perfect Power.indices

variable [Finite Q] (hr : RadicalFree Q)

include hr

theorem powers : Nonempty (∀ M : minima Q, Power M) := by
  apply Classical.nonempty_pi.mpr
  intro M
  have hna : ¬ IsMulCommutative M.val := by
    intro h
    exact (minimal M).nontrivial (hr M.val inferInstance inferInstance)
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := (minimal M).power hna
  exact ⟨⟨T,inferInstance,inferInstance,inferInstance,inferInstance,ι,Fintype.ofFinite ι,e⟩⟩

theorem separate (P : ∀ M : minima Q, Power M) (g : Q)
    (hg : ∀ M, Simple.conjugation (P M).equivalence g = 1) : g = 1 := by
  let K := ⨅ M, (Simple.conjugation (P M).equivalence).ker
  have : K.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  have hk : K = ⊥ := by
    by_contra hn
    obtain ⟨N,hn',hle,hm⟩ := exists_minimalNormal K hn
    let M : minima Q := ⟨N,hn',hm⟩
    have he := hle.trans (iInf_le (fun A =>
      (Simple.conjugation (P A).equivalence).ker) M)
    rw [Simple.conjugation_kernel] at he
    have : IsMulCommutative N := Subgroup.le_centralizer_iff_isMulCommutative.mp he
    exact hm.nontrivial (hr N hn' inferInstance)
  have hm : g ∈ K := Subgroup.mem_iInf.mpr (fun M => MonoidHom.mem_ker.mpr (hg M))
  rwa [hk,Subgroup.mem_bot] at hm

theorem order [Fintype (minima Q)] (P : ∀ M : minima Q, Power M) :
    abelianOrder Q ≤ ∏ i : (Σ M, (P M).index), 4 * Simple.outerMax (P i.1).T := by
  let f := fun M => Simple.conjugation (P M).equivalence
  have h := abelianOrder.subdirect Finset.univ f (fun g hg =>
    hr.separate P g (fun M => hg M (Finset.mem_univ _)))
  apply h.trans
  rw [Fintype.prod_sigma]
  apply Finset.prod_le_prod
  intro M _
  change abelianOrder (f M).range ≤ ∏ _ : (P M).index, 4 * Simple.outerMax (P M).T
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]
  exact Simple.conjugation_order _

end GI.RadicalFree
