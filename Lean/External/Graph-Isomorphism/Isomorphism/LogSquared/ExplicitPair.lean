module

public import Isomorphism.LogSquared.ExplicitPull

@[expose] public section

/-!
# Intersection as two stationary constraints

The row action is trivial. The constraints on the two diagonal
cells can be different, so neither may be discarded.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Vector.Homogeneous.Terminal
variable {v n d : ℕ} {c : Cover (Fin v)}

def still (c : Cover (Fin v)) : RightAction c.denote (Fin 2) where
  act i _ := i
  act_one _ := rfl
  act_mul _ _ _ := rfl

variable (a b : GeneratorCoset c.group)

def twoCells (i j : Fin 2) : Reply c :=
  if i = j then some (if i = 0 then a else b) else none

theorem diagonal {i j : Fin 2} {g : c.denote} :
    g ∈ projected c (twoCells a b i j) ↔
      i = j ∧ g ∈ projected c (some (if i = 0 then a else b)) := by
  by_cases he : i = j
  · simp only [twoCells,he,ite_true,true_and]
  rw [twoCells,ite_eq_right he]
  exact iff_of_false (fun h => h) (fun h => he h.1)

theorem pair_law :
    Compatible (still c) (fun i j => projected c (twoCells a b i j)) where
  moves _ _ _ h := ((diagonal a b).mp h).1
  ternary := by
    intro i i' j j' g h k hg hh hk
    obtain ⟨rfl,ha₁⟩ := (diagonal a b).mp hg
    obtain ⟨rfl,ha₂⟩ := (diagonal a b).mp hh
    obtain ⟨rfl,ha₃⟩ := (diagonal a b).mp hk
    exact (diagonal a b).mpr ⟨rfl,rightSet_ternary _ _ ha₁ ha₂ ha₃⟩

theorem pair_exact :
    Matches (still c) (fun i j => projected c (twoCells a b i j)) =
      projected c (some a) ∩ projected c (some b) := by
  ext g
  constructor
  · intro h
    exact ⟨((diagonal a b).mp (h 0)).2,((diagonal a b).mp (h 1)).2⟩
  · intro h i
    refine (diagonal a b).mpr ⟨rfl,?_⟩
    split
    · exact h.1
    · exact h.2

end GI.LogSquared.Explicit
end
