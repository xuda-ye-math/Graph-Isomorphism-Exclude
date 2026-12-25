module

public import GITheory.LogSquared.Models.MapClassical
public import GITheory.LogSquared.Models.MapPolar

@[expose] public section

/-!
# A single field implementation per cardinality suffices
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {K : Type} [Field K] [DecidableEq T] {u : List T}

theorem Hit.equiv {G : Type} [Group G] [Finite G] (hu : ∀ x, x ∈ u) (h : Hit u G) :
    Nonempty (Central G ≃* T) := by
  classical
  let _ := Fintype.ofFinite G
  have hw : ∀ g : G, g ∈ Finset.univ.toList := fun _ => by simp
  obtain ⟨_,hr,_⟩ := h _ hw
  obtain ⟨e,_⟩ := identify_sound hu (central_all hw) hr
  exact ⟨e.symm⟩

theorem Hit.move {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (hu : ∀ x, x ∈ u) (hc : Complete u) (h : Hit u G) (f : G ≃* H) : Hit u H := by
  obtain ⟨e⟩ := h.equiv hu
  obtain ⟨w⟩ := change_cover e f
  exact hit hu hc w

theorem Located.move [Finite F] [Finite K] {b : Parameter} (hu : ∀ x, x ∈ u)
    (hc : Complete u) (h : Located u F b) (e : F ≃+* K) : Located u K b := by
  rcases h with hl | ⟨n,hm,hs⟩ | ⟨r,ha,hs⟩ | ho
  · exact .inl (hl.move hu hc (SpecialLinearGroup.mapEquiv _ e))
  · obtain ⟨f⟩ := map_sp e n
    exact .inr (.inl ⟨n,hm,hs.move hu hc f⟩)
  · obtain ⟨f⟩ := map_su e b.m (b.p^r)
    exact .inr (.inr (.inl ⟨r,ha,hs.move hu hc f⟩))
  refine .inr (.inr (.inr ?_))
  intro _ v hv
  classical
  let _ := Fintype.ofFinite F
  have hw : ∀ x : F, x ∈ Finset.univ.toList := fun _ => by simp
  obtain ⟨A,hA,hg⟩ := ho _ hw
  obtain ⟨f⟩ := map_omega e A
  have hr := polar_regular e A ((polarTest_iff hw A).mp (List.mem_filter.mp hA).2)
  exact ⟨A.map e,List.mem_filter.mpr ⟨arrays_all hv _ _,(polarTest_iff hv _).mpr hr⟩,
    hg.move hu hc f⟩

omit [Field F] [Field K] [DecidableEq T] in
theorem Sizes.move {m : ℕ} (h : Sizes T F m) (he : Nat.card F = Nat.card K) :
    Sizes T K m := by
  refine ⟨h.dimension,?_,?_⟩
  · rw [← he]; exact h.matrices
  · intro d hd
    rw [← he]
    exact h.vectors hd

theorem any_field [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    Cheap T ∨ ∃ b ∈ parameters u.length, ∀ (K : Type) [Field K] [Finite K],
      Nat.card K = b.p^b.a → Sizes T K b.m ∧ Located u K b := by
  rcases recognition h ha hu hun with ht|⟨hn,hc⟩
  · exact .inl ht
  obtain ⟨b,hb,F,_,_,hf,hs,hl⟩ := locate hu hc hn.named
  refine .inr ⟨b,hun.symm ▸ hb,?_⟩
  intro K _ _ hk
  have he := hf.trans hk.symm
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  let e : F ≃+* K := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, he])
  exact ⟨hs.move he,hl.move hu hc e⟩

end GI.LogSquared.Models

