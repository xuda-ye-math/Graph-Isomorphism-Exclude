module

public import GITheory.LogSquared.Models.Families
public import GITheory.Group.Height.Proper.Classical
public import GITheory.Group.LinearRoot.Five

@[expose] public section

/-!
# Generation by a bounded list and a single conjugacy class
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Simple GI.LinearRoot

/-- A bounded prefix may take arbitrary images. The tail ranges in a
single conjugacy class, and its tuple count has an absolute exponent. -/
def Seeded (T : Type) [Group T] : Prop :=
  ∃ (r : List T) (t : T) (s : List T), listGroup (r ++ s) = ⊤ ∧
    r.length ≤ 5 ∧ (∀ x ∈ s, x ∈ conjugatesOf t) ∧
    (conjugatesOf t).ncard ^ s.length ≤ Nat.card T ^ 64

theorem short_seed [Finite T] {r : List T}
    (hg : listGroup r = ⊤) (hl : r.length ≤ 5) : Seeded T :=
  ⟨r, 1, [], by simpa using hg, hl, by simp, by
    rw [List.length_nil, pow_zero]
    exact Nat.one_le_pow _ _ Nat.card_pos⟩

theorem linear_seed [Finite T] (h : ProjectiveLinear.{0,0} T) : Seeded T := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  obtain ⟨p,hp,_⟩ := quotient e
  obtain ⟨c,hc⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨g,hg⟩ := realize F (finRotate (n+2))
  let i : Fin (n+2) := 0
  have h := (rotate_ne i).symm
  let r := [g, SpecialLinearGroup.transvection h (1:F),
    SpecialLinearGroup.transvection h.symm (-1:F),
    SpecialLinearGroup.transvection h (c:F),
    SpecialLinearGroup.transvection h.symm (-(c:F)⁻¹)]
  have hr : listGroup r = ⊤ := by
    apply top_unique
    intro a _
    apply five_generate _ hc hg isCycle_finRotate rotate_ne h
    all_goals apply Subgroup.subset_closure; simp [r]
  apply short_seed (r := r.map p)
  · rw [listGroup_map,hr,Subgroup.map_top,MonoidHom.range_eq_top.mpr hp]
  · rw [List.length_map]; exact le_rfl

end GI.LogSquared.Models

