module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightEndpoints

@[expose] public section

/-! # Represent the scalar test algebra by endomorphisms of the cyclic space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

abbrev EndSpace := RowEnd c.u.F c.U
abbrev endModule : Module c.Z c.EndSpace := Module.compHom _ (algebraMap c.Z c.u.F)
attribute [local instance] endModule
abbrev endTower : IsScalarTower c.Z c.u.F c.EndSpace := IsScalarTower.of_compHom _ _ _
attribute [local instance] endTower

abbrev slotBasis := rowEndBasis c.base
abbrev cols := Coordinates.fromBasis (tower c.s.field c.slotBasis)
abbrev endRow (T : c.EndSpace) := Elimination.row c.cols.tests T
abbrev smallRow (v : c.U) := Elimination.row c.rows.tests v
abbrev E := GI.LogSquared.Positions.Mixed.Chart.ones c.a.D (Reached.space c.u) c.u.left c.l.k.val
abbrev gens := GI.LogSquared.Positions.Mixed.Chart.rowList c.a.D (Reached.space c.u) c.l.k.val c.U c.hit.gens c.hit.top
    c.i.1.1 c.i.1.2 c.r
abbrev terms := Scalar.coordinates c.E c.base c.gens

theorem slotEntry (T : c.EndSpace) (j : Fin (c.rs.length*c.rs.length)) :
    c.slotBasis.repr T j = c.base.repr (T.unop (c.base j.modNat)) j.divNat :=
  matrix_entry c.base T.unop j

theorem right_apply (g : c.l.Eligible c.u) (T : c.EndSpace) (v : c.U) :
    (((Scalar.regular c.E).action.act g T).unop v).val =
      (Reached.space c.u).action.act g.val (T.unop v).val :=
  (c.E.lift_apply g (T.unop v)).trans
    (DFunLike.congr_fun ((Reached.space c.u).move_basic g.val) _)

abbrev tests := GI.LogSquared.Positions.Mixed.Chart.basis c.a.D (Reached.space c.u)
  c.l.k.val c.U c.hit.gens c.hit.top c.i.1.1 c.i.1.2 c.E c.base
  c.d.layout c.l.k.property
  (ticket_length c.a.D c.l.k (Reached.space c.u) c.u.left c.hit.gens c.hit.top c.i c.hi)

theorem testAt (j : Fin c.terms.length) :
    (c.tests j).val = c.terms.get j := by
  have p := scalar_rows c.a.D (Reached.space c.u) c.l.k.val c.U c.hit.gens c.hit.top
    c.d.layout c.l.k.property c.i.1.1
    (ticket_length c.a.D c.l.k (Reached.space c.u) c.u.left c.hit.gens c.hit.top c.i c.hi)
    c.i.1.2 c.E c.base
  exact rowsBasis_apply c.terms p.2.2 p.2.1 j

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
