module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIReduce.Vector.Affine.Descent.Residual

@[expose] public section

/-!
# Coordinate identities for the two children of an affine cut

Quotient probes apply the original forms to the reduced representative.
Restricted probes read the original vectors without changing their order.
The formulas allow redundant spanning rows and redundant forms.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) V) (rs : List V)

theorem outside_row (v : V) :
    Elimination.row (c.outside rs).tests ((rowSpan (ZMod p) rs).mkQ v) =
      Elimination.row c.tests (reduceRows rs c.tests v) := by
  simp only [Elimination.row,Elimination.values,Coordinates.outside,List.map_map]
  rfl

theorem inside_values (v : rowSpan (ZMod p) rs) :
    Elimination.values (c.inside rs).tests v = Elimination.values c.tests v.val := by
  simp only [Elimination.values,Coordinates.inside,List.map_map]
  rfl

theorem inside_row (v : rowSpan (ZMod p) rs) :
    Elimination.row (c.inside rs).tests v = Elimination.row c.tests v.val :=
  congrArg Codec.nat.list.put (inside_values c rs v)

theorem inside_rows (xs : List (rowSpan (ZMod p) rs)) :
    Elimination.rows (c.inside rs).tests xs =
      Elimination.rows c.tests (xs.map (rowSpan (ZMod p) rs).subtype) := by
  rw [Elimination.rows,Elimination.rows,List.map_map]
  exact congrArg Codec.nat.list.list.put
    (List.map_congr_left fun v _ => inside_values c rs v)

theorem inside_basis :
    Elimination.rows (c.inside rs).tests (c.inside rs).gens =
      Elimination.rows c.tests rs := by
  rw [inside_rows,Coordinates.inside,Coordinates.innerRows_map]

end

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (C : M.Cut)

theorem upper_images (g : M.G) :
    images C.upper g = (images M g).map C.U.mkQ := by
  change (M.coords.gens.map C.U.mkQ).map ((M.action.quotient C.U C.stable).act g) =
    (M.coords.gens.map (M.action.act g)).map C.U.mkQ
  simp only [List.map_map]
  rfl

theorem upper_offsets (x : Job M) :
    C.upper.gens.map (x.quotient C).f = (M.gens.map x.f).map C.U.mkQ := by
  rw [List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Change
