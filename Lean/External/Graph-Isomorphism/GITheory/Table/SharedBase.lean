module

public import GITheory.Table.AlignedWreath

@[expose] public section

/-!
# Reading a common wreath coordinate

Evaluation at one coordinate is multiplicative on the subgroup of wreath
elements whose base maps are constant. A returned coset contained in that
subgroup can be projected by evaluating each listed generator and the
representative. Outside the subgroup no such multiplicativity is needed.
-/

namespace GI.Tables

variable {G I : Type} [Group G]

def shared (G I : Type) [Group G] : Subgroup (Wreath G I) where
  carrier := {w | ∀ i j, w.base i = w.base j}
  one_mem' _ _ := rfl
  mul_mem' {_ _} hx hy i j := congrArg₂ (· * ·) (hx i j) (hy _ _)
  inv_mem' {_} hx _ _ := congrArg Inv.inv (hx _ _)

namespace Shared

variable (i : I)

def read (w : Wreath G I) : G := w.base i

theorem mul (x y : Wreath G I) (h : y ∈ shared G I) :
    read i (x * y) = read i x * read i y := congrArg (x.base i * ·) (h _ _)

theorem inv (x : Wreath G I) (h : x ∈ shared G I) :
    read i x⁻¹ = (read i x)⁻¹ := congrArg Inv.inv (h _ _)

theorem image (l : List (Wreath G I)) (h : listGroup l ≤ shared G I) :
    listGroup (l.map (read i)) = read i '' (listGroup l : Set (Wreath G I)) := by
  ext g
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ⟨w, Subgroup.subset_closure hw, rfl⟩
    | one => exact ⟨1, (listGroup l).one_mem, rfl⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨x, hx, rfl⟩ := ih
      obtain ⟨y, hy, rfl⟩ := ik
      exact ⟨x * y, (listGroup l).mul_mem hx hy, mul _ _ _ (h hy)⟩
    | inv _ _ ih =>
      obtain ⟨x, hx, rfl⟩ := ih
      exact ⟨x⁻¹, (listGroup l).inv_mem hx, inv _ _ (h hx)⟩
  · rintro ⟨x, hx, rfl⟩
    change x ∈ listGroup l at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure (List.mem_map.mpr ⟨x, hx, rfl⟩)
    | one => exact Subgroup.one_mem _
    | mul x y _ hy ih ik =>
      rw [mul _ _ _ (h hy)]
      exact Subgroup.mul_mem _ ih ik
    | inv x hx ih =>
      rw [inv _ _ (h hx)]
      exact Subgroup.inv_mem _ ih

def project (a : GeneratorCoset (Wreath G I)) : GeneratorCoset G :=
  ⟨a.generators.map (read i), read i a.rep⟩

theorem project_exact (a : GeneratorCoset (Wreath G I))
    (h : a.solutions ⊆ shared G I) :
    (project i a).solutions = read i '' a.solutions := by
  have hr : a.rep ∈ shared G I := h (mem_rightSet_self _ _)
  have hg : listGroup a.generators ≤ shared G I := fun x hx =>
    ((shared G I).mul_mem_cancel_right hr).mp (h ((mul_mem_rightSet _ _ _).mpr hx))
  ext g
  rw [GeneratorCoset.solutions, project, mem_rightSet, ← SetLike.mem_coe, image _ _ hg]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x * a.rep, (mul_mem_rightSet _ _ _).mpr hx, ?_⟩
    rw [mul _ _ _ hr, he, inv_mul_cancel_right]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x * a.rep⁻¹, hx, by
      rw [mul _ _ _ ((shared G I).inv_mem hr), inv _ _ hr]⟩

theorem answer_exact (a : Option (GeneratorCoset (Wreath G I)))
    (h : (GeneratorCoset.interpret a).solutions ⊆ shared G I) :
    (GeneratorCoset.interpret (a.map (project i))).solutions =
      read i '' (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => exact (Set.image_empty _).symm
  | some z => exact project_exact i z h

end Shared

end GI.Tables
