module

public import GITheory.Abelian.Letters.Stabilize

@[expose] public section

/-!
# Canonical stabilizer of a short support

The derived subgroup of the full inverse image is intrinsic to the
support. Its lift fixes the image pointwise, even when the denominator
acts by nonscalar operators centralizing the represented group.
-/

namespace GI.Abelian.Letters

open Equiv

variable {I : Type*} [DecidableEq I] (m : I → ℕ)

open scoped commutatorElement

def pointGroup (b : ∀ i, Finset (Fin (m i))) : Subgroup (Alt m) where
  carrier := {g | ∀ i, ∀ x ∈ b i, (g i).val x = x}
  one_mem' := by intro _ _ _; rfl
  mul_mem' := by
    intro g h hg hh i x hx
    change (g i).val ((h i).val x) = x
    rw [hh i x hx,hg i x hx]
  inv_mem' := by
    intro g hg i x hx
    change (g i).val.symm x = x
    exact ((g i).val.symm_apply_eq).mpr (hg i x hx).symm

omit [DecidableEq I] in
theorem mem_pointGroup {b : ∀ i, Finset (Fin (m i))} {g : Alt m} :
    g ∈ pointGroup m b ↔ ∀ i, ∀ x ∈ b i, (g i).val x = x := Iff.rfl

variable (s : Finset (Positions (sizes m)))

theorem point_range (i : I) (g : alternatingGroup (Fin (m i)))
    (hg : ∀ x ∈ reserve m s i, g.val x = x) : g ∈ (embed (otherMap m s i)).range := by
  have h (x : Fin (m i)) : g.val x ∈ (reserve m s i)ᶜ ↔ x ∈ (reserve m s i)ᶜ := by
    rw [Finset.mem_compl,Finset.mem_compl]
    apply not_congr
    refine ⟨fun h => ?_,fun h => (hg x h).symm ▸ h⟩
    have he := g.val.injective (hg _ h)
    rwa [he] at h
  let u : Perm (Other m s i) := g.val.subtypePerm h
  have hu : Perm.viaEmbeddingHom (otherMap m s i) u = g.val := by
    apply Equiv.ext
    intro x
    change u.viaEmbedding (otherMap m s i) x = g.val x
    by_cases hx : x ∈ Set.range (otherMap m s i)
    · obtain ⟨y,rfl⟩ := hx
      rw [Perm.viaEmbedding_apply]
      rfl
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
    exact (hg _ (by
      by_contra hn
      exact hx ⟨⟨x,Finset.mem_compl.mpr hn⟩,rfl⟩)).symm
  have he : u ∈ alternatingGroup (Other m s i) := by
    rw [Perm.mem_alternatingGroup,← sign_embedding (otherMap m s i),hu]
    exact Perm.mem_alternatingGroup.mp g.property
  exact ⟨⟨u,he⟩,Subtype.ext hu⟩

namespace Lift

variable {H Q R : Type*} [Group H] [Group Q] [Ring R] (L : Lift H Q R)

theorem derived_fixes {S : Subgroup Q} {x : R} (h : S ≤ (L.fixes x).map L.q) :
    ⁅S.comap L.q,S.comap L.q⁆ ≤ L.fixes x := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  obtain ⟨u,hu,he⟩ := h ha
  obtain ⟨v,hv,hf⟩ := h hb
  have he' : L.f ⁅a,b⁆ = L.f ⁅u,v⁆ := by
    rw [map_commutatorElement,map_commutatorElement,L.replace_left he.symm,L.replace_right hf.symm]
  change (L.f ⁅a,b⁆ : R) * x = x
  rw [he']
  let K := L.fixes x
  exact K.mul_mem (K.mul_mem (K.mul_mem hu hv) (K.inv_mem hu)) (K.inv_mem hv)

end Lift

namespace Template

variable [Fintype I] {n : ℕ} (T : Template n) {H R : Type*} [Group H] [Ring R]
    (L : Lift H (Alt m) R)

theorem point_lifts (hs : ((T.system m).blocks L).Maximal s) :
    pointGroup m (reserve m s) ≤ (L.fixes (T.picked m s L)).map L.q := by
  let A (i : I) := (embed (otherMap m s i)).range
  apply le_trans (b := Subgroup.pi Set.univ A)
  · intro g hg
    exact (Subgroup.mem_pi _).mpr (fun i _ => point_range m s i _ (hg i))
  apply Subgroup.pi_le_iff.mpr
  intro i h hh
  obtain ⟨w,⟨v,rfl⟩,rfl⟩ := hh
  have he := T.all_fixed m s L hs i
  have hv : v ∈ L.fixedImage (otherGroup m s i) (T.picked m s L) := by
    rw [he]
    exact Subgroup.mem_top _
  exact hv

end Template
end GI.Abelian.Letters
