module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read
public import GIMachine.Quartic.Elimination.Intersect

@[expose] public section

/-!
# Reading the quotient coordinates of an invariant cut

The separating forms of the quotient are the original tests applied
to the linear normal form modulo the listed rows. The code preserves
the order of all tests and all supplied vectors, including repetitions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic GI.FiniteAlgebra

namespace Frame

variable (F : Frame) (C : F.N.Cut)

theorem upper_values (v : F.N.V) :
    (F.upper C).values (C.U.mkQ v) =
      F.values (FiniteAlgebra.reduceRows C.rows F.N.coords.tests v) := by
  change Elimination.values (F.N.coords.outside C.rows).tests (C.U.mkQ v) = _
  rw [Elimination.values,Coordinates.outside,List.map_map]
  rfl

theorem upper_rows (xs : List F.N.V) :
    (F.upper C).rows (xs.map C.U.mkQ) =
      Elimination.rows (Elimination.residualTests F.N.coords C.rows) xs := by
  rw [Elimination.residual_table]
  change Codec.nat.list.list.put ((xs.map C.U.mkQ).map (F.upper C).values) =
    Codec.nat.list.list.put ((xs.map _).map F.values)
  erw [List.map_map,List.map_map]
  exact congrArg Codec.nat.list.list.put (List.map_congr_left fun v _ => F.upper_values C v)

end Frame

variable {α : Type} {Γ : Context α} {F : α → Frame}

namespace Data

variable (h : Data Γ F) (C : ∀ a, (F a).N.Cut)
    (hc : Word Γ (fun a => (F a).rows (C a).rows))

include h hc

theorem project (xs : ∀ a, List (F a).N.V)
    (hx : Word Γ (fun a => (F a).rows (xs a))) :
    Word Γ (fun a => ((F a).upper (C a)).rows ((xs a).map (C a).U.mkQ)) := by
  apply (Elimination.residual (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords) xs (fun a => (C a).rows) h.prime h.width hx hc).congr
  intro a
  exact ((F a).upper_rows (C a) (xs a)).symm

theorem projectRow (x : ∀ a, (F a).N.V)
    (hx : Word Γ (fun a => (F a).row (x a))) :
    Word Γ (fun a => ((F a).upper (C a)).row ((C a).U.mkQ (x a))) := by
  apply (Elimination.reduceRows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (fun a => (F a).N.coords.tests) (fun a => (C a).rows) x h.prime h.width hc hx).congr
  intro a
  exact congrArg Codec.nat.list.put ((F a).upper_values (C a) (x a)).symm

end Data
end GI.RAM.First.Quartic.Inflation.Solvable
