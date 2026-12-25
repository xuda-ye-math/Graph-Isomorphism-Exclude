module

public import GITheory.Group.Linear.Family.Schur
public import GITheory.Group.Linear.Family.Fixed

@[expose] public section

/-!
# Halving the dimension after deleting one perfect factor

Choose a minimal nonzero invariant subspace for the remaining factors.
It must be moved by the deleted factor, since the full family acts
irreducibly. The two translates are disjoint by minimality and have
equal dimension. Every remaining factor still acts nontrivially.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}

theorem exists_minimal [Finite V] (h : ¬ Simple s f) :
    ∃ U : Submodule K V, Invariant s f U ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∀ W : Submodule K V, Invariant s f W → W ≤ U → W ≠ U → W = ⊥ := by
  unfold Simple at h
  push Not at h
  obtain ⟨V',hv,hb,ht⟩ := h
  let X := {U : Submodule K V | Invariant s f U ∧ U ≠ ⊥ ∧ U ≠ ⊤}
  obtain ⟨U,hu⟩ := (Set.toFinite X).exists_minimal ⟨V',hv,hb,ht⟩
  refine ⟨U,hu.1.1,hu.1.2.1,hu.1.2.2,?_⟩
  intro W hw hle hne
  by_contra hb'
  exact hne (le_antisymm hle (hu.2 ⟨hw,hb',fun he =>
    hu.1.2.2 (top_unique (he ▸ hle))⟩ hle))

variable [DecidableEq ι]

theorem Simple.moved (hs : Simple s f) {i : ι} {U : Submodule K V}
    (hu : Invariant (s.erase i) f U) (hb : U ≠ ⊥) (ht : U ≠ ⊤) :
    ∃ (g : G i) (x : V), x ∈ U ∧ f i g x ∉ U := by
  by_contra! h
  apply ht
  apply (hs U _).resolve_left hb
  intro j hj
  by_cases he : j = i
  · subst j
    exact h
  exact hu j (Finset.mem_erase.mpr ⟨he,hj⟩)

theorem Simple.half [Finite V] [∀ i, Group.IsPerfect (G i)] (hs : Simple s f)
    (ha : Active s f) (hc : Commuting s f) {i : ι} (hi : i ∈ s) :
    ∃ (U : Submodule K V) (hu : Invariant (s.erase i) f U),
      Active (s.erase i) hu.restrict ∧ 0 < Module.finrank K U ∧
      2 * Module.finrank K U ≤ Module.finrank K V := by
  obtain ⟨U,hu,hb,ht,hmin⟩ := exists_minimal (delete_not_simple ha hc hi)
  obtain ⟨g,x,hx,hx'⟩ := hs.moved hu hb ht
  let W := U.comap (f i g).toLinearMap
  have hw : Invariant (s.erase i) f (U ⊓ W) := by
    intro j hj k y hy
    refine ⟨hu j hj k _ hy.1,?_⟩
    obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
    change f i g (f j k y) ∈ U
    rw [hc j hjs i hi hne k g y |>.symm]
    exact hu j (Finset.mem_erase.mpr ⟨hne,hjs⟩) k _ hy.2
  have hbot := hmin _ hw inf_le_left (fun he =>
    hx' (show x ∈ U ⊓ W from he.symm ▸ hx).2)
  have he : Module.finrank K U = Module.finrank K W := by
    have hm := ((f i g).symm.submoduleMap U).finrank_eq
    rw [Submodule.map_equiv_eq_comap_symm] at hm
    exact hm
  have hd := U.finrank_sup_add_finrank_inf_eq W
  rw [Submodule.finrank_eq_zero.mpr hbot,← he] at hd
  have hle := (U ⊔ W : Submodule K V).finrank_le
  have hp : Module.finrank K U ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  exact ⟨U,hu,hs.restrict_active ha hc (Finset.erase_subset _ _) hu hb,by omega,by omega⟩

end GI.Linear.Family
