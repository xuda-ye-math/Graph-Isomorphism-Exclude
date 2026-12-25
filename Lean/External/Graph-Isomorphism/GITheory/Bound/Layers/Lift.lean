module

public import GITheory.Bound.Layers.Orbit

@[expose] public section

/-!
# Recording the orbit representatives on a cover

A breadth-first transversal in a quotient can be generated on the
original rows. Its projection is the same list, including order and
the choice of the first representative for each reached point.
-/

namespace GI.Sift

variable {G H X : Type} [Group G] [Group H] (ρ : RightAction H X)
    (x : X) (f : G →* H) (l s : List G)

theorem letters_map : (letters s).map f = letters (s.map f) := by
  simp only [letters,List.map_append,List.map_map,Function.comp_def,map_inv]

theorem expand_map : (expand s l).map f = expand (s.map f) (l.map f) := by
  simp only [expand,List.map_append,List.map_flatMap,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro r _
  simp only [← letters_map,List.map_map,Function.comp_def,map_mul]

variable [DecidableEq X]

theorem prune_map : (prune (ρ.comap f) x l).map f = prune ρ x (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [prune,List.map_cons,List.map_cons,prune,← ih,List.filter_map]
    rfl

theorem stages_map (n : ℕ) :
    (stages (ρ.comap f) x s n).map f = stages ρ x (s.map f) n := by
  induction n with
  | zero => simp [stages]
  | succ n ih => rw [stages,stages,prune_map,expand_map,ih]

end GI.Sift
