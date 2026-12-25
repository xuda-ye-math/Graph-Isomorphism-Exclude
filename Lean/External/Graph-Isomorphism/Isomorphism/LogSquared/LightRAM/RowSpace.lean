module

public import Isomorphism.LogSquared.LightRAM.UnitMove
public import Isomorphism.LogSquared.LightRAM.Jobs

@[expose] public section

/-! # The retained space with the same expanded rows as the source span -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

namespace RowCut

variable (b : RowCut)

abbrev k := b.rs.length
abbrev subBasis : Basis (Fin b.k) b.x.B.F b.U := b.x.N.spaceBasis b.roll b.i
abbrev slotBasis := rowEndBasis b.subBasis

abbrev subModule : Module (ZMod b.x.B.p) b.U := Module.compHom _ (algebraMap _ b.x.B.F)
attribute [local instance] subModule
abbrev subTower : IsScalarTower (ZMod b.x.B.p) b.x.B.F b.U :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] subTower

abbrev subPrime := tower b.x.B.e b.subBasis
abbrev rows := Coordinates.fromBasis b.subPrime
abbrev row (v : b.U) := Elimination.row b.rows.tests v
abbrev inclusion := b.U.subtype.restrictScalars (ZMod b.x.B.p)

theorem extendsAt (j : Fin b.k) : (b.subBasis j).val = b.rs.get j :=
  rowsBasis_apply _ b.spans (b.x.N.R.cyclic_spec b.I b.x.N.D b.x.N.b b.x.N.x).2.1 j

theorem native : (Coordinates.fromBasis b.subBasis).gens.map b.U.subtype = b.rs := by
  change ((List.finRange b.k).map b.subBasis).map b.U.subtype = b.rs
  rw [List.map_map]
  have h : ⇑b.U.subtype ∘ b.subBasis = b.rs.get := funext b.extendsAt
  rw [h]
  exact List.map_get_finRange _

theorem expanded : b.rows.gens.map b.inclusion = ExtensionRows.expand b.x.B.e b.rs := by
  change ((List.finRange (b.k*b.x.B.k)).map (tower b.x.B.e b.subBasis)).map b.U.subtype = _
  rw [tower_rows,ExtensionRows.expand,ExtensionRows.expand]
  simp only [Transport.expandRows,List.map_flatMap,List.map_map,Function.comp_def,map_smul]
  conv => rhs; rw [← b.native,List.flatMap_map]

end RowCut

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
