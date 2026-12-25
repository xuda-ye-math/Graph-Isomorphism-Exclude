module

public import Isomorphism.LogSquared.CoordinateRAM.RowRestriction
public import Isomorphism.LogSquared.CoordinateRAM.QuadraticInstalled
public import GIMachine.First.Cap.Log

@[expose] public section

/-! # Read the exact row cutoff in scalar dimension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.LogSquared.Coordinates
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

theorem frame_weight {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) :
    N.action.weight = N.dimension / N.scalarDegree := by
  rw [GI.FiniteAlgebra.LinearRight.weight, ← N.action.commutant_eq N.opBasis,
    Module.finrank_eq_card_basis N.scalarOperators, Fintype.card_fin, N.dimension_eq]

include h

theorem weight_num : Num Γ (fun b => (y b).N.action.weight) := by
  have t := First.Atom.Prime.divide h.data.dimension (h.data.scalarBasis (fun b => (y b).D)).size
  exact t.congr fun b => (frame_weight (y b).N).symm

theorem threshold_num : Num Γ (fun b => Cutoff.threshold (y b).N.action.weight) := by
  have u := Num.const Γ 64
  have v := (Num.const Γ 129).mul (Cap.log_num ((weight_num h).add (Num.const Γ 2)))
  have w : Num Γ (fun b => Cutoff.slots (y b).N.action.weight) :=
    (u.iteLe v v u).congr fun _ => (max_def ..).symm
  exact Cap.log_num (w.add (Num.const Γ 2))

theorem chartWidths : Widths Γ y := by
  have r : SelectedRead := by
    refine familyDispatch ?_
    intro d l
    cases d <;> cases l
    · exact linearFamily
    · exact symplecticFamily
    · exact unitaryFamily
    · exact quadraticFamily
  intro β Δ e inc j hj
  exact widths h (subsets h) (extraVisible (localCounts (countsOfRead r)) y h) e inc j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
