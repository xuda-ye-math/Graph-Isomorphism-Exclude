module

public import GITheory.Abelian.Preliminary.Direct.Support

@[expose] public section

/-!
# Lifting a linked tuple simultaneously

A linked tuple agrees locally on every class of equal projection kernels.
Inside the product of accepted subgroups the independent class corrections
lift all components at once, up to the product of the centers.
-/

namespace GI.Abelian.Preliminary.Direct

open Subgroup Function

variable {D I : Type*} [Group D] {K : I → Type} [∀ i, Group (K i)]
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] (f : ∀ i, D →* K i)

def Linked (x : ∀ i, K i) : Prop :=
  ∀ i, ∃ d : D, ∀ j, blocks E f j = blocks E f i →
    row E f j d = action (E j) (x j)

theorem on_block {i j : I} (he : blocks E f j = blocks E f i) {a b : D}
    (ha : row E f i a = row E f i b) : row E f j a = row E f j b := by
  have h : a*b⁻¹ ∈ blocks E f i := by
    rw [blocks,MonoidHom.mem_ker,map_mul,map_inv,ha,mul_inv_cancel]
  rw [← he,blocks,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at h
  exact h

theorem linked_mul {x : ∀ i, K i} (h : Linked E f x) (d : D) :
    Linked E f (fun j => x j * f j d) := by
  intro i
  obtain ⟨t,ht⟩ := h i
  exact ⟨t*d,fun j hj => by rw [map_mul,ht j hj,map_mul]; rfl⟩

theorem linked_one : Linked E f 1 := by
  intro i
  exact ⟨1,fun j _ => by rw [map_one,Pi.one_apply,map_one]⟩

variable [Finite I] [∀ i, Finite (K i)]

theorem lift (h : ∀ i, Heavy.Accept (E i)) (hf : ∀ i, Surjective (f i))
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) {x : ∀ i, K i}
    (hx : ∀ i, x i ∈ E i) (hl : Linked E f x) :
    ∃ d : D, (∀ j, f j d ∈ E j) ∧ ∀ j, row E f j d = action (E j) (x j) := by
  have aux (s : Set I) (hs : s.Finite) :
      ∃ d : D, (∀ j, f j d ∈ E j) ∧ ∀ j ∈ s, row E f j d = action (E j) (x j) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1,fun j => by rw [map_one]; exact one_mem _, by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨d,hd,he⟩ := ih
      obtain ⟨t,ht,htE,ht1⟩ := support E f h hf equiv i (x i * (f i d)⁻¹)
        (mul_mem (hx i) (inv_mem (hd i)))
      obtain ⟨b,hb⟩ := hl i
      have hi : row E f i (t*d) = row E f i b := by
        rw [hb i rfl]
        change action _ (f i (t*d)) = _
        rw [map_mul,ht,inv_mul_cancel_right]
      refine ⟨t*d,fun j => by rw [map_mul]; exact mul_mem (htE j) (hd j),?_⟩
      intro j hj
      by_cases hji : blocks E f j = blocks E f i
      · exact (on_block E f hji hi).trans (hb j hji)
      · have hne : j ≠ i := by intro e; subst j; exact hji rfl
        rw [map_mul,ht1 j hji,one_mul]
        exact he j ((Set.mem_insert_iff.mp hj).resolve_left hne)
  obtain ⟨d,hd,he⟩ := aux Set.univ (Set.toFinite _)
  exact ⟨d,hd,fun j => he j (Set.mem_univ j)⟩

theorem lift_center (h : ∀ i, Heavy.Accept (E i)) (hf : ∀ i, Surjective (f i))
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) {x : ∀ i, K i}
    (hx : ∀ i, x i ∈ E i) (hl : Linked E f x) :
    ∃ d : D, ∀ j, x j * (f j d)⁻¹ ∈ (center (E j)).map (E j).subtype := by
  obtain ⟨d,hd,he⟩ := lift E f h hf equiv hx hl
  refine ⟨d,fun j => ?_⟩
  have hc : x j * (f j d)⁻¹ ∈ centralizer (E j : Set (K j)) := by
    rw [← central_iff,map_mul,map_inv,← he j]
    exact mul_inv_cancel _
  exact ⟨⟨_,mul_mem (hx j) (inv_mem (hd j))⟩,mem_center_iff.mpr
    (fun y => Subtype.ext (mem_centralizer_iff.mp hc _ y.property)),rfl⟩

end GI.Abelian.Preliminary.Direct
