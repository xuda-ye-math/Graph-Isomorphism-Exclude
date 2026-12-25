module

public import GITheory.Group.Height.Retained

@[expose] public section

/-!
# One residual update

Intersect the derived subgroup of the preceding residual with all
simple kernels whose price fits and whose prescribed action kills the
corresponding lower residual. This is an equality in the ambient
group, independent of presentations and simple quotient coordinates.
-/

namespace GI.Height.residual

open Function

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {j : ℕ} {F : Subgroup G} [F.Normal]

theorem cut_quotient (h : At j (G ⧸ F)) : At (j+1) (G ⧸ cut (j+1) F) := by
  let q := QuotientGroup.mk' (cut (j+1) F)
  have hq : Surjective q := QuotientGroup.mk'_surjective _
  have := (inferInstance : F.Normal).map q hq
  have hd : Detected (j+1) (F.map q) := cut_detected q hq (QuotientGroup.ker_mk' _)
  exact (hd.witness (h.equiv (QuotientGroup.quotientQuotientEquivQuotient _ _
    (cut_le _ F)).symm)).at_succ

theorem cut_killed (q : G →* H) (hq : Surjective q) (h : At (j+1) H) :
    cut (j+1) (residual j G) ≤ q.ker := by
  let F := residual j G
  have := (normal j G).map q hq
  have hw : Witness j (F.map q) := by
    have aux : ∀ (N : Subgroup H) (_ : N.Normal), N = residual j H → Witness j N := by
      rintro _ _ rfl
      exact witness h
    exact aux _ inferInstance (map q hq j)
  rintro _ ⟨x,hx,rfl⟩
  have hx' : q.subgroupMap F x ∈ commutator (F.map q) :=
    Subgroup.map_derivedSeries_le_derivedSeries _ 1 ⟨x,hx.1,rfl⟩
  have hu : q.subgroupMap F x = 1 := by
    apply hw.1 _ hx'
    intro T _ _ _ p hp
    have : Finite T := Finite.of_surjective _ hp
    exact hx.2 T (p.comp (q.subgroupMap F)) (hp.comp (q.subgroupMap_surjective F))
      (hw.pull q hq hp)
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val hu)

theorem succ (j : ℕ) (G : Type) [Group G] [Finite G] :
    residual (j+1) G = cut (j+1) (residual j G) := by
  apply le_antisymm (le (cut_quotient (quotient j G)))
  have h := cut_killed _ (QuotientGroup.mk'_surjective _) (quotient (j+1) G)
  rwa [QuotientGroup.ker_mk'] at h

theorem mem_succ (x : residual j G) :
    x.val ∈ residual (j+1) G ↔ x ∈ commutator (residual j G) ∧
      ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
        (p : residual j G →* T), Surjective p → price T ≤ j+1 →
        (∀ d ∈ residual (j+1-price T) G, Controls p d) → p x = 1 := by
  rw [succ,mem_cut]
  exact ⟨fun h => ⟨h.1,fun T _ _ _ _ p hp ht hc => h.2 T p hp (paid_iff.mpr ⟨ht,hc⟩)⟩,
    fun ⟨hd,hh⟩ => ⟨hd,fun T _ _ _ _ p hp ha =>
      hh T p hp (paid_iff.mp ha).1 (paid_iff.mp ha).2⟩⟩

end GI.Height.residual


