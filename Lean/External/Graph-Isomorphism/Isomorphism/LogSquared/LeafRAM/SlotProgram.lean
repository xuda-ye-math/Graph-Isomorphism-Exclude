module

public import Isomorphism.LogSquared.LeafRAM.SlotBasis

@[expose] public section

/-! # Tensor data in the original presentation

All operators are written on the returned child. The identification with
a tensor product specifies what those operators do. The algorithm needs
no matrix for a chosen isomorphism with an abstract tensor product, and
the input contains no such isomorphism.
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

namespace Root
open Module GI.RAM.First.Atom

variable (x : Root)

open GI.Vector.Coordinates.Decompose
open scoped TensorProduct

def tensorOutput :=
  Driver.frame x.surveyOutput ++ (Driver.frame x.motions ++
    (Driver.frame x.activeUnits ++ x.others))

theorem tensorCost : CoreRAM.Polynomial packet tensorOutput := by
  apply CoreRAM.polynomial
  intro α Γ e w
  exact (Fields.frame_word (surveyRead (e := e) w)).append
    ((Fields.frame_word (motionsRead (z := e) w)).append
      ((Fields.frame_word (allUnits (z := e) w)).append (othersRead (z := e) w)))

structure ElementarySpec (j : x.chief.otherSlots) : Prop where
  listing : Listing (x.chief.slotOrder j.val)
  represents : ∀ t : x.elementaryGroup j,
    ChiefSection.project (x.chief.lower j.val).group (x.chief.upper j.val).group
      (x.chief.slotRep j.val t) = t
  commutes : IsMulCommutative (x.elementaryGroup j)
  exponent : let r := Nat.minFac (x.otherWidth j ^ 2)
    r.Prime ∧ ∀ t : x.elementaryGroup j, t ^ r = 1
  size : Nat.card (x.elementaryGroup j) = x.otherWidth j ^ 2 ∧
    (x.allReps j).length = x.otherWidth j ^ 2
  basis : ∃ B : Basis (x.elementaryGroup j) x.scalar
      (End x.scalar (Fin (x.otherWidth j) → x.scalar)),
    ∀ t, ∃ (T : End x.scalar x.last.child.V) (c : x.scalarˣ),
      T.restrictScalars (ZMod x.p) =
        x.chief.implementation j.val (x.chief.slotRep j.val t).val ∧
      LinearEquiv.conjAlgEquiv x.scalar x.tensor.e T =
        (c : x.scalar) • slot x.scalar x.factor (.inr j) (B t)

structure TensorSpec : Prop where
  survey : x.SurveySpec
  projection : x.last.embed.range.index ≤ x.N.dimension
  field : x.rank * x.delta = x.last.child.dimension
  dimension : x.last.child.dimension ≤ x.N.dimension
  product : (∏ a, x.width a) * (∏ j, x.otherWidth j) = x.delta
  remaining : Listing x.chief.lineSlots
  elementary : ∀ j, 2 ≤ x.otherWidth j → x.ElementarySpec j
  units : ∀ a (r s : Fin (x.localSize a)), ∃ T : End x.scalar x.last.child.V,
    T.restrictScalars (ZMod x.p) = x.embedded a r s ∧
    LinearEquiv.conjAlgEquiv x.scalar x.tensor.e T =
      slot x.scalar x.factor (.inl a) (Physical.baseUnit x.chief a r s)
  action : ∀ g, ∃ c : x.scalarˣ, ∀ v, x.tensor.e (x.last.child.powerBase.representation.act g v) =
    (c : x.scalar) • x.tensor.motion.operator g (x.tensor.e v)
  moves : ∀ g a, x.tensor.motion.π g (.inl a) = .inl (x.chief.activePerm g a) ∧
    x.movement g (x.chief.activeRank a) = x.chief.activeRank (x.chief.activePerm g a)
  fixed : ∀ g j, x.tensor.motion.π g (.inr j) = .inr j

/-- One polynomial-time program for the projection, scalar field,
quotient presentations, supported dual lines, ambient embeddings and
the action on factor names. There is no slot-size hypothesis here. -/
theorem tensorProgram :
    ∃ (P : Program) (b : ℕ), ∀ x : Root, x.TensorSpec ∧
      RunsIn P x.packet x.tensorOutput ((x.packet.length+2)^b) := by
  obtain ⟨P,b,run⟩ := tensorCost
  obtain ⟨_,_,sv⟩ := survey
  refine ⟨P,b,fun y => ⟨⟨(sv y).1,y.dimensions.1,y.dimensions.2.1,y.dimensions.2.2.1,
    y.exactProduct,y.chief.lineSlots_spec,?_,y.embeddedUnit,y.acts,y.moves,y.fixed⟩,run y⟩⟩
  intro j h
  exact ⟨y.listsAll j,y.readsBack j,y.chief.other_abelian j h,
    y.chief.section_exponent j h,y.elementarySize j h,y.liftedBasis j h⟩

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
