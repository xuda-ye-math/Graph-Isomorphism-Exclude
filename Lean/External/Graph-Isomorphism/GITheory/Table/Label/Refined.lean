module

public import GITheory.Table.Label.Fragment

@[expose] public section

/-!
# Imposing the fragment transporters

Each fragment inherits its parent's cell and one new coset constraint.
A parent move always lifts to a move on the complete fragment list.
The new constraints still satisfy the rectangle law.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H] {M : Subgroup H} {g : H}
    (L : Side H I) (R : Side H J) (T : I → J → Set H) (P : Subgroup H)

def refined (u : I × H) (v : J × H) :=
  T u.1 v.1 ∩ {g | Same P (u.2 * L.label u.1 * g) (v.2 * R.label v.1)}

theorem refined_rectangle (h : Rectangle T) : Rectangle (refined L R T P) := by
  intro x x' y y' g a b hg ha hb
  refine ⟨h hg.1 ha.1 hb.1, ?_⟩
  have he := ((hg.2.post a⁻¹).trans ha.2.back).post b
  change Same P _ _
  rw [← mul_assoc, ← mul_assoc]
  exact he.trans hb.2

theorem refined_moves (l : List H) :
    Moves (L.fragments l) (R.fragments l) (refined L R T P) P :=
  fun _ _ _ _ _ h => h.2

variable {P} {l : List H} (hp : Reps P M l)

include hp in
theorem sends {x y : H} (h : Same M (x * g) y) {a : H} (ha : a ∈ l) :
    ∃ b ∈ l, Same P (a * x * g) (b * y) := by
  have hm : a * x * g * y⁻¹ ∈ M := by
    rw [mul_assoc a, mul_assoc a]
    exact M.mul_mem (hp.inside a ha) h
  obtain ⟨b,hb,he⟩ := hp.cover _ hm
  have ht := he.symm.post y
  rw [inv_mul_cancel_right] at ht
  exact ⟨b,hb,ht⟩

include hp in
theorem all_fragments (hm : Moves L R T M) (hg : g ∈ Match L R T) :
    g ∈ Match (L.fragments l) (R.fragments l) (refined L R T P) := by
  constructor
  · rintro ⟨i,a⟩ h
    obtain ⟨hi,ha⟩ := (L.fragment_mem _ _ _).mp h
    obtain ⟨j,hj,he⟩ := hg.1 _ hi
    obtain ⟨b,hb,hh⟩ := sends hp (hm hi hj he) ha
    exact ⟨(j,b),(R.fragment_mem _ _ _).mpr ⟨hj,hb⟩,he,hh⟩
  · rintro ⟨j,b⟩ h
    obtain ⟨hj,hb⟩ := (R.fragment_mem _ _ _).mp h
    obtain ⟨i,hi,he⟩ := hg.2 _ hj
    obtain ⟨a,ha,hh⟩ := sends hp (hm hi hj he).back hb
    refine ⟨(i,a),(L.fragment_mem _ _ _).mpr ⟨hi,ha⟩,he,?_⟩
    have ht := hh.back
    rw [inv_inv] at ht
    exact ht

end GI.Tables.Label
