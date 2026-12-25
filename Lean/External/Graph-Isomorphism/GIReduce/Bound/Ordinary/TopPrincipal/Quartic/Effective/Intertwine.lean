module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Compare

@[expose] public section

/-!
# Checking the transport of two projectors

The local action takes the first projector to the second exactly
when the two matrix products coincide. No matrix inverse is needed.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F R : Type} [Zero F] (f : ∀ q : Op F, Reply q)
    (rs : List R) (A B T : Matrix R R F)

def multiply : Plan F (Entries (R × R) F) :=
  Query.visit (fun j : R × R =>
    (dot (A j.1) (load rs (fun k => B k j.2))).bind fun v => .done (j,v)) (rs ×ˢ rs)

theorem multiply_length :
    ((multiply rs A B).run f).length = rs.length ^ 2 := by
  rw [multiply,Query.visit_run,List.length_map,List.length_product,sq]

theorem multiply_count : ((multiply rs A B).requests f).length ≤
    rs.length ^ 2 * (2 * rs.length) := by
  rw [sq,← List.length_product]
  apply Query.visit_count
  intro j _
  simp only [Query.requests_bind,Query.requests,List.append_nil,dot_count,load,
    List.length_map,Nat.le_refl]

variable [One F] [Neg F]

def intertwine : Plan F Bool :=
  (multiply rs T A).bind fun x => (multiply rs B T).bind fun y => same x y

theorem intertwine_count : ((intertwine rs A B T).requests f).length ≤
    rs.length ^ 2 * (4 * rs.length + 3) := by
  rw [intertwine,Query.requests_bind,Query.requests_bind,List.length_append,List.length_append]
  refine Nat.le_trans (Nat.add_le_add (multiply_count f _ _ _)
    (Nat.add_le_add (multiply_count f _ _ _) (same_count f _ _))) ?_
  rw [multiply_length]
  exact le_of_eq (by ring)

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F R : Type} [Field F] [DecidableEq F] [Fintype R] {rs : List R} (hr : Listing rs)
    (A B T : Matrix R R F)

include hr in
theorem multiply_run : (multiply rs A B).run arithmetic =
    load (rs ×ˢ rs) (fun j => (A * B) j.1 j.2) := by
  rw [multiply,Query.visit_run]
  apply List.map_congr_left
  intro j _
  rw [Query.run_bind,Query.run,dot_load hr]
  rfl

include hr in
theorem intertwine_run :
    (intertwine rs A B T).run arithmetic = true ↔ T * A = B * T := by
  rw [intertwine,Query.run_bind,Query.run_bind,multiply_run hr,multiply_run hr,
    same_load,(load_injective hr.prod).eq_iff]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    rw [h]

end GI.Vector.Coordinates.Decompose.Effective
