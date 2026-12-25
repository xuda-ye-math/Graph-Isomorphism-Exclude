module

public import GITheory.Group.Semisimple.CentralProjection
public import GITheory.Group.Services.Factors

@[expose] public section

/-!
# Automorphisms transport the lifted components

An automorphism permutes the minimal normal subgroups, then permutes
their individual simple factors. A compatible automorphism upstairs
must carry a perfect lift onto the corresponding perfect lift because
the projection has central kernel.
-/

namespace GI.RadicalFree

variable {Q C : Type*} [Group Q] [Group C] (P : ∀ M : minima Q, Power M)

theorem component_range (M : minima Q) (i : (P M).index) :
    (component P ⟨M,i⟩).range =
      (Simple.factor (P M).T i).map
        (M.val.subtype.comp (P M).equivalence.symm.toMonoidHom) := by
  let e := (Simple.factorEquiv (P M).T i).symm
  let f := M.val.subtype.comp (P M).equivalence.symm.toMonoidHom
  change ((f.comp (Simple.factor (P M).T i).subtype).comp e.toMonoidHom).range = _
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_top,
    MonoidHom.range_comp,Subgroup.subtype_range]

theorem component_card (i : Index P) :
    Nat.card (component P i).range = Nat.card (simpleType P i) :=
  (Nat.card_congr (MonoidHom.ofInjective (component_injective P i)).toEquiv).symm

theorem component_transport (e : MulAut Q) (i : Index P) :
    ∃ j : Index P, (component P i).range.map e.toMonoidHom = (component P j).range := by
  obtain ⟨M,i⟩ := i
  let N : minima Q := ⟨M.val.map e.toMonoidHom,
    (show M.val.Normal from inferInstance).map e.toMonoidHom e.surjective,
    (minimal M).map_equiv e⟩
  let t : ((P M).index → (P M).T) ≃* ((P N).index → (P N).T) :=
    (P M).equivalence.symm.trans ((e.subgroupMap M.val).trans (P N).equivalence)
  have := (show (Simple.factor (P M).T i).Normal from inferInstance).map
    t.toMonoidHom t.surjective
  obtain ⟨j,hj⟩ := (Simple.minimal_iff_factor _).mp ((Simple.factor_minimal i).map_equiv t)
  refine ⟨⟨N,j⟩,?_⟩
  rw [component_range,component_range,← hj,Subgroup.map_map,Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  let z : N.val := (e.subgroupMap M.val) ((P M).equivalence.symm x)
  change z.val = ((P N).equivalence.symm ((P N).equivalence z)).val
  rw [MulEquiv.symm_apply_apply]

variable {p : C →* Q} (D : ∀ i : Index P, Lift p (component P i))

theorem lift_transport (hz : p.ker ≤ Subgroup.center C) (e : MulAut Q) (u : MulAut C)
    (he : ∀ x, p (u x) = e (p x)) (i : Index P) :
    ∃ j : Index P, Nat.card (simpleType P j) = Nat.card (simpleType P i) ∧
      (D i).L.map u.toMonoidHom ≤ (D j).L := by
  obtain ⟨j,hj⟩ := component_transport P e i
  refine ⟨j,?_,?_⟩
  · rw [← component_card,← component_card,← hj,Subgroup.card_map_of_injective e.injective]
  · have : Group.IsPerfect ((D i).L.map u.toMonoidHom) :=
      Group.IsPerfect.ofSurjective (u.toMonoidHom.subgroupMap_surjective _)
    apply CentralProjection.perfect_le p hz
    rw [Subgroup.map_map,
      show p.comp u.toMonoidHom = e.toMonoidHom.comp p from MonoidHom.ext he,
      ← Subgroup.map_map,(D i).mapped,(D j).mapped,hj]

end GI.RadicalFree
