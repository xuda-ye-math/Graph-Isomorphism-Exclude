module

public import Isomorphism.LogSquared.LeafRAM.SlotLetters

@[expose] public section

/-! # The actual input for the short dual line calculation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Module GI.Vector.Coordinates.Alternating GI.LogSquared.Alphabet
open scoped Root

namespace AlternatingRow
variable (u : AlternatingRow)

theorem positive : Nontrivial u.X := by
  have h := (u.root.chief.refinement_degree u.a).1
  let _ : NeZero (u.root.chief.refinement.dim (.inl u.a)) := ⟨by omega⟩
  unfold X Frame.Chief.movingSpace
  infer_instance

abbrev axes := SlotFrame.display u.root.chief u.a

abbrev c := Coordinates.fromBasis (ExtensionRows.tower u.root.basis u.axes.dualBasis)

def dual : ShortDual.SlotInput where
  p := u.root.p
  F := u.K
  V := u.X
  pos := u.positive
  j := u.model.count
  seven := u.model.seven
  ρ := u.ρ
  simple := u.simple
  c := u.c
  gens := u.generators.map u.lift
  generated := u.generated

theorem labels : u.dual.labels = u.generators.map (fun g => (u.label g).val) := by
  change (((u.generators.map u.lift).map (dualLift u.ρ).q).map u.letters.subtype) = _
  rw [List.map_map,List.map_map]
  rfl

theorem matrices : u.dual.matrices = u.generators.map
    (fun g => LinearMap.GeneralLinearGroup.ofLinearEquiv (u.operator g).dualMap) := by
  change ((u.generators.map u.lift).map (dualLift u.ρ).f) = _
  rw [List.map_map]
  rfl

theorem dimension : u.dual.dim = u.root.width u.a := by
  change finrank u.K (Fin (u.root.width u.a) → u.K) = _
  rw [Module.finrank_pi,Fintype.card_fin]

end AlternatingRow

end GI.LogSquared.Wide.Wire.LeafPlay
end
