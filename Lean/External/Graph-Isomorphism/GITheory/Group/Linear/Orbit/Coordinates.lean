module

public import GITheory.Group.Linear.Orbit.Scan

@[expose] public section

/-!
# Explicit coordinates in an orbit decomposition

Test each potential coordinate by two span tests. One checks the selected
color and the other checks the span of all remaining colors. This avoids
forming a product of sets of coefficients.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ}

namespace Blocks

variable (B : Blocks H t)

theorem project_sum (i : Fin t) (y : ∀ j, B.space j) :
    B.project i (∑ j, (y j).val) = y i := by
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    exact B.project_other (Ne.symm hj) (y j)),B.project_self]

theorem project_move (g : H) (i : Fin t) (y : V) :
    (B.project (B.perm g i) (g.val y)).val = g.val (B.project i y).val := by
  obtain ⟨z,rfl⟩ := B.sum.surjective y
  simp only [map_sum,B.project_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj
    exact B.project_other ((B.perm g).injective.ne (Ne.symm hj)) ⟨_,B.move g j (z j)⟩)]
  exact congrArg Subtype.val (B.project_self _ ⟨_,B.move g i (z i)⟩)

/-- Executable coordinate evaluation and a covering list of the tagged points. -/
structure Explicit where
  compute : ∀ i, V → B.space i
  correct : ∀ i y, compute i y = B.project i y
  points : List (Σ i, B.space i)
  covers : ∀ x, x ∈ points

end Blocks

namespace Scan.Colors

variable {x : V} (C : Colors H x) (hx : x ≠ 0)

def rest (i : Fin C.L.n) : Finset V := C.S.filter fun y => C.L.number y ≠ i

theorem rest_le (i j : Fin C.L.n) (hj : j ≠ i) :
    C.space j ≤ Submodule.span K (C.rest i : Set V) := by
  apply Submodule.span_mono
  intro y hy
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hm,he.symm ▸ hj⟩

theorem rest_ker (i : Fin C.L.n) :
    Submodule.span K (C.rest i : Set V) ≤ LinearMap.ker ((C.blocks hx).project i) := by
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hy
  exact (C.blocks hx).project_other (Ne.symm he) ⟨y,C.contains (C.subset _ hm)⟩

theorem rest_mem (i : Fin C.L.n) (y : V) :
    y - ((C.blocks hx).project i y).val ∈ Submodule.span K (C.rest i : Set V) := by
  obtain ⟨z,rfl⟩ := (C.blocks hx).sum.surjective y
  rw [(C.blocks hx).project_sum]
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact Submodule.sum_mem _ fun j hj => C.rest_le i j (Finset.mem_erase.mp hj).1 (z j).property

variable [DecidableEq V] [Fintype V] [Fintype K] (pts : List V) (hpts : ∀ y, y ∈ pts)

def test (i : Fin C.L.n) (y z : V) : Bool :=
  decide (z ∈ span K (C.part i) ∧ y-z ∈ span K (C.rest i))

theorem test_iff (i : Fin C.L.n) (y z : V) :
    C.test i y z = true ↔ z = ((C.blocks hx).project i y).val := by
  rw [test,decide_eq_true_eq,mem_span,mem_span]
  constructor
  · rintro ⟨hz,hr⟩
    have he := LinearMap.mem_ker.mp (C.rest_ker hx i hr)
    rw [map_sub,sub_eq_zero,(C.blocks hx).project_self i ⟨z,hz⟩] at he
    exact congrArg Subtype.val he.symm
  rintro rfl
  exact ⟨((C.blocks hx).project i y).property,C.rest_mem hx i y⟩

include hx hpts in
theorem found (i : Fin C.L.n) (y : V) : (pts.find? (C.test i y)).isSome :=
  List.find?_isSome.mpr ⟨_,hpts _,(C.test_iff hx i y _).mpr rfl⟩

def compute (i : Fin C.L.n) (y : V) : (C.blocks hx).space i :=
  let h := C.found hx pts hpts i y
  let z := (pts.find? (C.test i y)).get h
  ⟨z,by
    have he := (C.test_iff hx i y z).mp (List.find?_some (Option.get_mem h))
    exact he.symm ▸ ((C.blocks hx).project i y).property⟩

theorem compute_correct (i : Fin C.L.n) (y : V) :
    C.compute hx pts hpts i y = (C.blocks hx).project i y :=
  Subtype.ext ((C.test_iff hx i y _).mp
    (List.find?_some (Option.get_mem (C.found hx pts hpts i y))))

def explicit : (C.blocks hx).Explicit where
  compute := C.compute hx pts hpts
  correct := C.compute_correct hx pts hpts
  points := (List.finRange C.L.n).flatMap fun i =>
    pts.map fun y => ⟨i,C.compute hx pts hpts i y⟩
  covers := by
    rintro ⟨i,z⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨z.val,hpts _,by rw [C.compute_correct,(C.blocks hx).project_self]⟩⟩

end Scan.Colors
end GI.Linear
