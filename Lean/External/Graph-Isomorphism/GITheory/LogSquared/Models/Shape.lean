module

public import GITheory.LogSquared.Models.ClassSeed

@[expose] public section

/-!
# A table-search invariant preserved by every isomorphism
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {U : Type} [Group U]

structure Shape (r : List T) (t : T) (s : List T) : Prop where
  head : r.length ≤ 5
  tail : s.length ≤ Nat.card T
  inside : ∀ x ∈ s, x ∈ conjugatesOf t
  volume : (conjugatesOf t).ncard ^ s.length ≤ Nat.card T ^ 64

theorem trim [Finite T] (h : Seeded T) :
    ∃ (r : List T) (t : T) (s : List T), Shape r t s ∧ listGroup (r ++ s) = ⊤ := by
  classical
  obtain ⟨r,t,s,hg,hr,hs,hv⟩ := h
  have hp : 0 < (conjugatesOf t).ncard :=
    (Set.ncard_pos).mpr ⟨t, IsConj.refl _⟩
  refine ⟨r,t,s.dedup,⟨hr,(List.nodup_dedup _).length_le_natCard,
    fun x hx => hs x (List.mem_dedup.mp hx),
    (Nat.pow_le_pow_right hp (List.dedup_sublist s).length_le).trans hv⟩, ?_⟩
  have he : listGroup s.dedup = listGroup s := by
    unfold listGroup
    congr 1
    ext x
    exact List.mem_dedup
  rwa [listGroup_append, he, ← listGroup_append]

theorem class_image (e : T ≃* U) (t : T) :
    e '' conjugatesOf t = conjugatesOf (e t) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact isConj_iff.mpr ⟨e g,by simp⟩
  · intro hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hx
    obtain ⟨y,rfl⟩ := e.surjective g
    exact ⟨y*t*y⁻¹,isConj_iff.mpr ⟨y,rfl⟩,by simp⟩

theorem Shape.map [Finite T] {r s : List T} {t : T} (h : Shape r t s) (e : T ≃* U) :
    Shape (r.map e) (e t) (s.map e) := by
  constructor
  · simpa only [List.length_map] using h.head
  · rw [List.length_map, ← Nat.card_congr e.toEquiv]
    exact h.tail
  · intro y hy
    rw [← class_image]
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,h.inside x hx,rfl⟩
  · rw [List.length_map, ← Nat.card_congr e.toEquiv, ← class_image]
    exact (Nat.pow_le_pow_left Set.ncard_image_le _).trans h.volume

end GI.LogSquared.Models

