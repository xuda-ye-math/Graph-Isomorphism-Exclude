module

public import GITheory.Vector.Homogeneous.Quartic.Residual.Transport

@[expose] public section

/-!
# The residual subgroup that needs a homogeneity test

The perfect lifts generate the derived subgroup of the full inverse
image of the socle. This describes the subgroup independently of the
decompositions of minimal normal subgroups, the lifts, and all choices
of a linear model.
-/

namespace GI.Quartic

open GI.RadicalFree Subgroup

variable {C Q : Type*} [Group C] [Group Q]

def socle (Q : Type*) [Group Q] : Subgroup Q :=
  ⨆ M : minima Q, M.val

def liftedSocle (p : C →* Q) : Subgroup C :=
  ⁅(socle Q).comap p, (socle Q).comap p⁆

variable (p : C →* Q) (P : ∀ M : minima Q, Power M) (D : ∀ i, Lift p (component P i))

theorem component_span : (⨆ i, (component P i).range) = socle Q := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro _ ⟨x,rfl⟩
    exact le_iSup (fun M : minima Q => M.val) i.1 (component_mem P i x)
  apply iSup_le
  intro M
  let f := M.val.subtype.comp (P M).equivalence.symm.toMonoidHom
  have hs : Simple.supported Set.univ ≤ (⨆ i, (component P i).range).comap f := by
    apply Simple.supported_le _ _ Set.finite_univ
    intro i _ x hx
    let e := Simple.factorEquiv (P M).T i
    apply (le_iSup (fun j => (component P j).range) ⟨M,i⟩ : _ ≤ _)
    refine ⟨e ⟨x,hx⟩,?_⟩
    change f (e.symm (e ⟨x,hx⟩)).val = f x
    rw [MulEquiv.symm_apply_apply]
  intro x hx
  have he := hs (show (P M).equivalence ⟨x,hx⟩ ∈ Simple.supported Set.univ from by simp)
  change ((P M).equivalence.symm ((P M).equivalence ⟨x,hx⟩)).val ∈ (⨆ i, (component P i).range) at he
  rwa [MulEquiv.symm_apply_apply] at he

theorem socle_image : (⨆ i, (D i).L).map p = socle Q := by
  rw [Subgroup.map_iSup]
  simp_rw [Lift.mapped]
  exact component_span P

theorem liftedSocle_eq (hz : p.ker ≤ center C) :
    liftedSocle p = ⨆ i, (D i).L := by
  have he := socle_image p P D
  have hl := map_le_iff_le_comap.mp he.le
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨x',hx',h1⟩ := he.ge (show p x ∈ socle Q from hx)
    obtain ⟨y',hy',h2⟩ := he.ge (show p y ∈ socle Q from hy)
    rw [CentralProjection.commutator_eq p hz h1.symm h2.symm]
    exact commutator_le_self _ (commutator_mem_commutator hx' hy')
  refine iSup_le fun i => ?_
  have hi := (le_iSup (fun j => (D j).L) i).trans hl
  rw [← commutator_eq_self (H := (D i).L)]
  exact commutator_mono hi hi

theorem liftedSocle_characteristic [Finite C] [Finite Q]
    (ho : Function.Surjective p) (hz : p.ker ≤ center C) (hr : RadicalFree Q) :
    (liftedSocle p).Characteristic := by
  obtain ⟨P⟩ := hr.powers
  obtain ⟨D⟩ := Classical.nonempty_pi.mpr fun i =>
    exists_lift p ho (component P i) (component_injective P i)
  rw [liftedSocle_eq p P D hz]
  exact Residual.stable p ho hz hr P D

end GI.Quartic
