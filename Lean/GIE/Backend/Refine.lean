module

public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-! # Monotone refinement in the original permutation group -/

namespace GIE

open GI GI.FiniteAlgebra.Transport

variable {G H : Type*} [Group G] [Group H]

/-- An exact transporter with an absolute length bound. -/
structure Fiber (X : Set G) (b : ℕ) where
  answer : Option (GeneratorCoset G)
  exact : answers answer = X
  short : ∀ z, answer = some z → z.generators.length ≤ b

namespace Fiber

variable {X Y : Set G} {b : ℕ}

def place (π : H →* G) (w : G) (a : GeneratorCoset H) : GeneratorCoset G :=
  ⟨a.generators.map π, π a.rep * w⟩

theorem place_exact (π : H →* G) (w : G) (a : GeneratorCoset H) :
    (place π w a).solutions = (fun h => π h * w) '' a.solutions := by
  ext g
  have e : g ∈ (place π w a).solutions ↔ g * w⁻¹ ∈ (a.project π).solutions := by
    simp only [GeneratorCoset.solutions,place,GeneratorCoset.project,mem_rightSet,
      mul_inv_rev,mul_assoc]
  rw [e,GeneratorCoset.project_correct]
  exact exists_congr fun h => and_congr_right fun _ => eq_mul_inv_iff_mul_eq

theorem place_map (π : H →* G) (w : G) (a : Option (GeneratorCoset H)) :
    answers (a.map (place π w)) = (fun h => π h * w) '' answers a := by
  cases a with
  | none => exact (Set.image_empty _).symm
  | some a => exact place_exact π w a

def image {U : Set H} (π : H →* G) (w : G) (a : Fiber U b) :
    Fiber ((fun h => π h * w) '' U) b where
  answer := a.answer.map (place π w)
  exact := by rw [place_map,a.exact]
  short := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hz
    simpa only [place,List.length_map] using a.short q hq

def ofEq (a : Fiber X b) (h : X = Y) : Fiber Y b :=
  ⟨a.answer,a.exact.trans h,a.short⟩

def empty (h : X = ∅) : Fiber X b := ⟨none,h.symm,by simp⟩

theorem in_old {z : GeneratorCoset G} (hz : z.solutions = X)
    (g : listGroup z.generators) : g.val * z.rep ∈ X := by
  rw [← hz,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
  exact g.property

theorem restrict_image (z : GeneratorCoset G) (hy : Y ⊆ z.solutions) :
    (fun g : listGroup z.generators => g.val * z.rep) '' {g | g.val * z.rep ∈ Y} = Y := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩; exact hg
  · intro h
    have hx : x * z.rep⁻¹ ∈ listGroup z.generators := hy h
    refine ⟨⟨_,hx⟩,?_,inv_mul_cancel_right _ _⟩
    change x * z.rep⁻¹ * z.rep ∈ Y
    rwa [inv_mul_cancel_right]

def refine (a : Fiber X b) (hy : Y ⊆ X)
    (next : ∀ z : GeneratorCoset G, z.solutions = X →
      Fiber {g : listGroup z.generators | g.val * z.rep ∈ Y} b) : Fiber Y b :=
  match h : a.answer with
  | none => empty (Set.eq_empty_of_subset_empty
      (by have h0 := a.exact; rw [h] at h0; exact hy.trans (h0.symm.subset)))
  | some z =>
    let hz : z.solutions = X := by have h0 := a.exact; rw [h] at h0; exact h0
    ((next z hz).image (listGroup z.generators).subtype z.rep).ofEq
      (restrict_image z (hz.symm ▸ hy))

end Fiber

end GIE
