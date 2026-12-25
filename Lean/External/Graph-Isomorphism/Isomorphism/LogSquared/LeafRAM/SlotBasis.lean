module

public import Isomorphism.LogSquared.LeafRAM.SlotProduct

@[expose] public section

/-! # Meaning of the elementary abelian records

Exactly one representative of each quotient element occurs. On an active
layer the implementing maps are the embedded members of an endomorphism
basis up to independently chosen nonzero scalars.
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

variable (j : x.chief.otherSlots)

abbrev elementaryGroup := x.chief.quotientSlot j.val

theorem listsAll : Listing (x.chief.slotOrder j.val) :=
  ChiefSection.Order.listing _ _ _ _

theorem readsBack (t : x.elementaryGroup j) :
    ChiefSection.project (x.chief.lower j.val).group (x.chief.upper j.val).group
      (x.chief.slotRep j.val t) = t :=
  ChiefSection.Order.pick_project _ _ _ _ _

variable (h : 2 ≤ x.otherWidth j)
include h

theorem elementarySize :
    Nat.card (x.elementaryGroup j) = x.otherWidth j ^ 2 ∧
    (x.allReps j).length = x.otherWidth j ^ 2 := by
  have e := x.chief.section_size j h
  refine ⟨e,?_⟩
  rw [allReps,List.length_map,← e]
  have b := x.listsAll j
  have f : Function.Bijective (x.chief.slotOrder j.val).get :=
    ⟨List.nodup_iff_injective_get.mp b.nodup,fun t => List.mem_iff_get.mp (b.full t)⟩
  exact (Nat.card_fin _).symm.trans (Nat.card_congr (Equiv.ofBijective _ f))

theorem liftedBasis :
    ∃ B : Basis (x.elementaryGroup j) x.scalar
        (End x.scalar (Fin (x.otherWidth j) → x.scalar)),
      ∀ t, ∃ (T : End x.scalar x.last.child.V) (c : x.scalarˣ),
        T.restrictScalars (ZMod x.p) =
          x.chief.implementation j.val (x.chief.slotRep j.val t).val ∧
        LinearEquiv.conjAlgEquiv x.scalar x.tensor.e T =
          (c : x.scalar) • slot x.scalar x.factor (.inr j) (B t) := by
  let _ : Fintype (x.chief.quotientSlot j.val) := Fintype.ofFinite _
  have : Fact (Nat.minFac (x.chief.nativeDim j.val ^ 2)).Prime :=
    ⟨(x.chief.section_exponent j h).1⟩
  let _ : NeZero (x.chief.nativeDim j.val) := ⟨x.chief.native_nonzero j.val⟩
  let A := x.chief.section_model j h
  refine ⟨A.basis,fun t => ?_⟩
  obtain ⟨c,e⟩ := x.chief.nativeLift_project j.val h (x.chief.slotRep j.val t)
  rw [x.readsBack j t] at e
  refine ⟨x.chief.nativeLift j.val _ h,c,x.chief.nativeLift_read j.val _ h,?_⟩
  rw [e,map_smul,x.otherUnit,A.basis_apply]
  rfl

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
