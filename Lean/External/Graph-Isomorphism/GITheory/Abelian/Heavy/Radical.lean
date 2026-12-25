module

public import GITheory.Abelian.Heavy.Projection
public import GITheory.Group.Linear.Residual
public import GITheory.Group.Services.ListMinimal

@[expose] public section

/-!
# Detecting accepted subgroups above the solvable radical

The radical quotient can be supplied by any surjection with solvable
kernel and radical-free image. In particular, the intersection computed
from a chief series gives such a quotient. A subgroup passing the
intrinsic test maps onto a nonabelian minimal normal subgroup.
-/

namespace GI.Abelian.Heavy

open Subgroup Function

variable {K Q : Type} [Group K] [Group Q] {f : K →* Q}

theorem radical_free (c : ChiefSeries K ⊤) : RadicalFree (K ⧸ c.intersection) :=
  RadicalFree.quotient _ (fun N _ _ => c.le_intersection N)

theorem nonabelian_minimum (free : RadicalFree Q) {M : Subgroup Q} [M.Normal]
    (hm : MinimalNormal M) : ¬ IsMulCommutative M :=
  fun _ => hm.nontrivial (free M inferInstance inferInstance)

/-- A perfect subgroup contained in the preimage of a normal image
already lies in the original normal subgroup if the kernel is solvable. -/
theorem perfect_le_of_image_le [Group.IsSolvable f.ker] {E P : Subgroup K}
    [E.Normal] [Group.IsPerfect P] (hle : P.map f ≤ E.map f) : P ≤ E := by
  let q := QuotientGroup.mk' E
  have h := map_le_iff_le_comap.mp hle
  rw [comap_map_eq] at h
  have le : P.map q ≤ f.ker.map q := by
    apply (map_mono (f := q) h).trans
    rw [Subgroup.map_sup,show E.map q = ⊥ from (Subgroup.map_eq_bot_iff _).mpr
      (QuotientGroup.ker_mk' E).ge,bot_sup_eq]
  have : Group.IsSolvable (f.ker.map q) :=
    Group.isSolvable_of_surjective (q.subgroupMap_surjective _)
  have : Group.IsSolvable (P.map q) :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective le)
  have := Group.IsPerfect.ofSurjective (q.subgroupMap_surjective P)
  have zero : P.map q = ⊥ := by
    by_contra hn
    have : Nontrivial (P.map q) := (P.map q).nontrivial_iff_ne_bot.mpr hn
    exact Group.IsPerfect.not_isSolvable (P.map q) inferInstance
  exact ((Subgroup.map_eq_bot_iff _).mp zero).trans (QuotientGroup.ker_mk' E).le

namespace Accept

variable [Finite K] {E : Subgroup K} [E.Normal] (h : Accept E)
include h

theorem minimal [Group.IsSolvable f.ker] (hf : Surjective f) (free : RadicalFree Q) :
    let _ := (inferInstance : E.Normal).map f hf
    MinimalNormal (E.map f) := by
  have := (inferInstance : E.Normal).map f hf
  constructor
  · intro he
    exact h.nonsolvable (Group.isSolvable_of_isSolvable_injective
      (inclusion_injective ((Subgroup.map_eq_bot_iff _).mp he)))
  · intro N hn hn'
    rcases h.separation (N.comap f) (hn.comap f) with le | central
    · exact Or.inr (le_antisymm hn' (map_le_iff_le_comap.mpr le))
    left
    have : IsMulCommutative N := by
      apply le_centralizer_iff_isMulCommutative.mp
      intro x hx
      obtain ⟨u,rfl⟩ := hf x
      apply mem_centralizer_iff.mpr
      intro y hy
      obtain ⟨v,hv,rfl⟩ := hn' hy
      rw [← map_mul,← map_mul,mem_centralizer_iff.mp (central (mem_comap.mpr hx)) _ hv]
    exact free _ hn inferInstance

theorem power [Group.IsSolvable f.ker] [Finite Q] (hf : Surjective f) (free : RadicalFree Q) :
    ∃ (T : Type) (_ : Group T), Finite T ∧ IsSimpleGroup T ∧ Group.IsPerfect T ∧
      ∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty ((E ⧸ center E) ≃* (ι → T)) := by
  have := (inferInstance : E.Normal).map f hf
  have hm := h.minimal hf free
  have ha := nonabelian_minimum free hm
  obtain ⟨e⟩ := center_equiv hm ha rfl (h.central_soluble f.ker)
  obtain ⟨T,g,fin,simple,perfect,I,fi,ne,⟨u⟩⟩ := hm.power ha
  exact ⟨T,g,fin,simple,perfect,I,fi,ne,⟨e.trans u⟩⟩

/-- The transitive action is explicitly by lifts in the original group. -/
theorem transitive [Group.IsSolvable f.ker] (hf : Surjective f) (free : RadicalFree Q)
    {A B : Subgroup (E.map f)} [A.Normal] [B.Normal]
    (ha : MinimalNormal A) (hb : MinimalNormal B) :
    let _ := (inferInstance : E.Normal).map f hf
    ∃ g : K, A.map (MulAut.conjNormal (f g)).toMonoidHom = B := by
  have := (inferInstance : E.Normal).map f hf
  have hm := h.minimal hf free
  obtain ⟨x,hx⟩ := hm.conjugate_factor (nonabelian_minimum free hm) ha hb
  obtain ⟨g,rfl⟩ := hf x
  exact ⟨g,hx⟩

end Accept
end GI.Abelian.Heavy
