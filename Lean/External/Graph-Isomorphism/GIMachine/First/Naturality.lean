module

public import GITheory.Bound.Layers.Lift
public import GITheory.Group.Sift.Schreier

@[expose] public section

/-!
# Exact transport of ordered Schreier lists along a homomorphism

The full sequence of retained elements matters for packet equality.
The first representative of an image is preserved even when other
elements in the source have the same projection.
-/

namespace GI.Sift

variable {G H X : Type} [Group G] [Group H] (ρ : RightAction H X)
    (x : X) (f : G →* H) (s R : List G) [DecidableEq X]

theorem find_image_map (y : X) :
    (R.find? (fun r => decide ((ρ.comap f).act x r = y))).map f =
      (R.map f).find? (fun z => decide (ρ.act x z = y)) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    rw [show (ρ.comap f).act x r = ρ.act x (f r) from rfl]
    cases decide (ρ.act x (f r) = y)
    · exact ih
    · rfl

theorem representative_map (g : G) :
    f (representative (ρ.comap f) x R g) = representative ρ x (R.map f) (f g) := by
  rw [representative,representative,← find_image_map]
  simp only [show (ρ.comap f).act x g = ρ.act x (f g) from rfl]
  split
  · exact map_one f
  · generalize R.find? _ = t
    cases t
    · exact map_one f
    · rfl

theorem residual_map (g : G) :
    f (residual (ρ.comap f) x R g) = residual ρ x (R.map f) (f g) := by
  rw [residual,map_mul,map_inv,representative_map]
  rfl

theorem schreierList_map :
    (schreierList (ρ.comap f) x s R).map f = schreierList ρ x (s.map f) (R.map f) := by
  rw [schreierList,schreierList,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  simp only [← letters_map,List.map_map,Function.comp_def,residual_map,map_mul]

variable [Fintype X]

theorem orbitReps_map :
    (orbitReps (ρ.comap f) x s).map f = orbitReps ρ x (s.map f) :=
  stages_map ρ x f s _

theorem stabilizerList_map :
    (stabilizerList (ρ.comap f) x s).map f = stabilizerList ρ x (s.map f) := by
  rw [stabilizerList,stabilizerList,schreierList_map,orbitReps_map]

end GI.Sift
