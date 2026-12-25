module

public import GITheory.Table.Product
public import GITheory.Table.Branches

@[expose] public section

/-!
# G1 and I4. Pulling answers back inside a specified coset

A lifting routine is needed only on the image of the supplied subgroup.
Its kernel list generates the kernel of that restriction. Values outside
the image are immaterial. The formulas below use generator lists throughout.
-/

namespace GI.Faithful

variable {G H : Type*} [Group G] [Group H]

/-- The two pieces of local G1 data used in the paired reduction. -/
structure Lifts (f : G →* H) (A : Subgroup G) where
  pick : H → G
  inside : ∀ y ∈ A.map f, pick y ∈ A
  maps : ∀ y ∈ A.map f, f (pick y) = y
  kernel : List G
  kernel_eq : listGroup kernel = A ⊓ f.ker

namespace Lifts

variable {f : G →* H} {A : Subgroup G} (r : Lifts f A)

def representative (u : G) (w : H) : G := r.pick (w * (f u)⁻¹) * u

theorem representative_mem {u : G} {w : H} (h : w ∈ RightSet (A.map f) (f u)) :
    r.representative u w ∈ RightSet A u :=
  (mul_mem_rightSet _ _ _).mpr (r.inside _ h)

theorem representative_maps {u : G} {w : H} (h : w ∈ RightSet (A.map f) (f u)) :
    f (r.representative u w) = w := by
  rw [representative, map_mul, r.maps _ h, inv_mul_cancel_right]

theorem pick_map (s : List H) (hs : listGroup s ≤ A.map f) :
    (s.map r.pick).map f = s := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun x hx =>
    r.maps x (hs (Subgroup.subset_closure hx))).trans (List.map_id _)

theorem generated (s : List H) (hs : listGroup s ≤ A.map f) :
    listGroup (s.map r.pick ++ r.kernel) = A ⊓ (listGroup s).comap f := by
  let B := A ⊓ (listGroup s).comap f
  have him : B.map f = listGroup s := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hs hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hk : B ⊓ f.ker = A ⊓ f.ker := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, (f.ker_le_comap _ h.2)⟩, h.2⟩⟩
  rw [listGroup_append, r.kernel_eq, ← hk]
  refine generated_by_image_kernel f ?_ ?_
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have h : y ∈ listGroup s := Subgroup.subset_closure hy
    exact ⟨r.inside y (hs h), (show f (r.pick y) ∈ listGroup s by rw [r.maps y (hs h)]; exact h)⟩
  · rw [← listGroup_map, r.pick_map s hs, him]

/-- Lift a successful test within the old coset, never into the whole group. -/
def pull (u : G) (d : GeneratorCoset H) : GeneratorCoset G :=
  ⟨d.generators.map r.pick ++ r.kernel, r.representative u d.rep⟩

theorem pull_exact (u : G) (d : GeneratorCoset H)
    (h : d.solutions ⊆ f '' RightSet A u) :
    (r.pull u d).solutions = RightSet A u ∩ f ⁻¹' d.solutions := by
  rw [project_coset] at h
  have hw := h (mem_rightSet_self _ _)
  have hs : listGroup d.generators ≤ A.map f := by
    rw [rightSet_eq_of_mem hw] at h
    intro y hy
    exact (mul_mem_rightSet y _ _).mp (h ((mul_mem_rightSet y _ _).mpr hy))
  have hx := r.representative_mem hw
  have he := r.representative_maps hw
  have hf : f ⁻¹' d.solutions =
      RightSet ((listGroup d.generators).comap f) (r.representative u d.rep) := by
    rw [← lift_coset, he]
    rfl
  rw [hf, rightSet_eq_of_mem hx, pull, GeneratorCoset.solutions, r.generated _ hs]
  rfl

def pullAnswer (u : G) (d : Option (GeneratorCoset H)) : Option (GeneratorCoset G) :=
  d.map (r.pull u)

theorem pullAnswer_exact (u : G) (d : Option (GeneratorCoset H))
    (h : (GeneratorCoset.interpret d).solutions ⊆ f '' RightSet A u) :
    (GeneratorCoset.interpret (r.pullAnswer u d)).solutions =
      RightSet A u ∩ f ⁻¹' (GeneratorCoset.interpret d).solutions := by
  cases d with
  | none => simp [pullAnswer, GeneratorCoset.interpret, CosetAnswer.solutions]
  | some d => exact r.pull_exact u d h

end Lifts

end GI.Faithful
