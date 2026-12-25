module

public import Isomorphism.LogSquared.LeafRAM.SlotSpec
public import Isomorphism.LogSquared.AlphabetRAM.Select
public import Isomorphism.LogSquared.DualRAM.Program
public import GIReduce.Algebra.Finite.ExtensionRows.Tower

@[expose] public section

/-! # The natural alphabet and dual lifts of a selected alternating factor

A request selects a row of the survey. Its promise asserts only that the
quotient is alternating of degree at least seven. The natural model comes
from the ordered presentation computed on the original permutation points.
-/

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

structure AlternatingRow where
  root : Root
  index : Fin root.chief.activeRows.length
  alternating : GI.Simple.NaturalAlternating
    (root.slotCover (root.chief.activeRows.get index)).denote

namespace AlternatingRow
variable (u : AlternatingRow)

abbrev a := u.root.chief.activeRows.get u.index
abbrev sectionGroup := u.root.slotCover u.a
abbrev model := Seven.chosen u.sectionGroup u.alternating
abbrev K := u.root.scalar
abbrev X := u.root.chief.movingSpace u.a
abbrev group := u.root.high u.a
abbrev letters := alternatingGroup (Fin u.model.count)
abbrev original := (u.root.slotIso u.a).symm.trans u.model.ident

def label : u.group →* u.letters :=
  u.original.toMonoidHom.comp (u.root.chief.upperRead u.a)

theorem letter (g : u.group) :
    u.label g = u.model.ident (u.sectionGroup.project (u.root.renumber u.a g)) := by
  change u.model.ident ((u.root.slotIso u.a).symm (u.root.chief.upperRead u.a g)) = _
  rw [← u.root.slotLabel u.a g,MulEquiv.symm_apply_apply]

def ρ : ProjectiveRight u.K u.letters u.X :=
  (u.root.chief.movingAction u.a).comap u.original.symm.toMonoidHom

theorem simple (U : Submodule u.K u.X)
    (h : ∀ g, ∀ v ∈ U, u.ρ.act g v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  apply u.root.chief.movingSimple u.a U
  intro t v hv
  obtain ⟨g,rfl⟩ := u.original.symm.surjective t
  exact h g v hv

abbrev operator (g : u.group) :=
  SlotFrame.action u.root.chief u.a (u.root.chief.upperFix u.a g)

theorem represents (g : u.group) :
    ∃ c : u.Kˣ, ∀ v, u.operator g v = (c : u.K) • u.ρ.act (u.label g) v := by
  change ∃ c : u.Kˣ, ∀ v, u.operator g v = (c : u.K) •
    (u.root.chief.movingAction u.a).act (u.original.symm
      (u.original (u.root.chief.upperRead u.a g))) v
  rw [MulEquiv.symm_apply_apply]
  have h := u.root.inner_matrix u.a g
  rw [u.root.slotLabel] at h
  exact h

def lift (g : u.group) : lifts u.ρ := by
  refine ⟨(u.label g,LinearMap.GeneralLinearGroup.ofLinearEquiv (u.operator g).dualMap),?_⟩
  obtain ⟨c,h⟩ := u.represents g
  refine ⟨c⁻¹,fun φ v => ?_⟩
  change φ (u.ρ.act (u.label g) v) = (c⁻¹ : u.Kˣ).val • φ (u.operator g v)
  rw [h,map_smul,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

abbrev generators := u.root.upperList u.a

theorem generated : listGroup ((u.generators.map u.lift).map (dualLift u.ρ).q) = ⊤ := by
  rw [List.map_map]
  change listGroup (u.generators.map u.label) = ⊤
  have h : listGroup u.generators = ⊤ := GI.Abelian.Heavy.Compute.generated _
  rw [listGroup_map,h]
  exact Subgroup.map_top_of_surjective u.label
    (u.original.surjective.comp (u.root.chief.upperRead_onto u.a))

end AlternatingRow

end GI.LogSquared.Wide.Wire.LeafPlay
end
