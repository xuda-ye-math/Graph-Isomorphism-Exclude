module

public import GIReduce.Bound.Enumeration.Source.Slot
public import GIReduce.Bound.Enumeration.Source.Family
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

/-!
# The selected factors as prime-field matrix tests

On the selected subgroup each action is inner. Use its coordinate
in the simple power decomposition to identify the conjugation on the
corresponding matrix algebra, then restrict scalars to the prime field.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.ChiefSection
open GI.Vector.Source

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)
    (i : C.selectedSlots) (g : C.selectedPreimage)

abbrev selectedFactor := C.simpleFactor i.1.val i.2
abbrev selectedLift := (C.nativeMotion i.1.val.val).act g.val

theorem selected_single (t : C.activeSeries.slotType i) :
    C.activeSeries.action i.1.val g.val⁻¹ (Pi.mulSingle i.2 t) =
      Pi.mulSingle i.2 ((C.selectedRead g i)⁻¹ * t * C.selectedRead g i) := by
  funext j
  rw [show g.val⁻¹ = (g⁻¹).val from rfl, C.selectedRead_coordinate (g⁻¹) i.1 _ j,
    map_inv, Pi.inv_apply]
  by_cases h : j = i.2
  · subst j
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,inv_inv]
  rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,mul_one,mul_inv_cancel]

theorem selected_conj (t : C.activeSeries.slotType i) :
    ∃ c : N.powerBase.Kˣ,
      (C.selectedLift i g).conj ((C.powerAction i.1.val).act (Pi.mulSingle i.2 t)).toLinearMap =
        (c : N.powerBase.K) • ((C.powerAction i.1.val).act
          (Pi.mulSingle i.2 ((C.selectedRead g i)⁻¹ * t * C.selectedRead g i))).toLinearMap := by
  have h := C.power_normalized i.1.val g.val (Pi.mulSingle i.2 t)
  rw [C.selected_single i g t] at h
  exact h

abbrev selectedAction := Origin.along N.action C.selectedPreimage

abbrev selectedMatrix := End N.powerBase.K (Fin (C.selectedFactor i).n → N.powerBase.K)

theorem selected_simple : IsSimpleRing (C.selectedMatrix i) := by
  have h : 2 ≤ (C.selectedFactor i).n := (C.refinement_degree (C.selectedEmbedding i)).1
  let : NeZero (C.selectedFactor i).n := ⟨by omega⟩
  exact IsSimpleRing.of_ringEquiv Matrix.toLinAlgEquiv'.toRingEquiv inferInstance

def selectedMap : C.selectedMatrix i →+* End (ZMod p) N.V where
  toFun A := ((C.nativeMap i.1.val.val) ((C.selectedFactor i).sub A)).restrictScalars (ZMod p)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' A B := by rw [map_mul,map_mul]; rfl
  map_zero' := by rw [map_zero,map_zero]; rfl
  map_add' A B := by rw [map_add,map_add]; rfl

theorem selected_compute (A : C.selectedMatrix i) :
    C.selectedAction.onEnd.act g (C.selectedMap i A) =
      (C.nativeMap i.1.val.val ((C.selectedLift i g).conj
        ((C.selectedFactor i).sub A))).restrictScalars (ZMod p) :=
  congrArg (fun T : End N.powerBase.K N.V => T.restrictScalars (ZMod p))
    (C.native_realizes g.val i.1.val.val ((C.selectedFactor i).sub A)).symm

theorem selected_actions : FactorTests.Actions C.selectedAction C.selectedRead C.selectedMap := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij A B
    exact congrArg (fun T : End N.powerBase.K N.V => T.restrictScalars (ZMod p))
      (C.refinement.commutes _ _ (Sum.inl_injective.ne (C.selectedEmbedding.injective.ne hij))
        A B).eq
  · rintro i g _ ⟨A,rfl⟩
    obtain ⟨B,hB⟩ := (C.selectedFactor i).conj_mem _ _ (C.selected_conj i g) A
    refine ⟨B,?_⟩
    rw [C.selected_compute i g]
    exact congrArg (fun T => (C.nativeMap i.1.val.val T).restrictScalars (ZMod p)) hB
  · rintro i g hg _ ⟨A,rfl⟩
    rw [C.selected_compute i g,(C.selectedFactor i).conj_trivial _ _ (C.selected_conj i g) hg]
    rfl
  · intro i
    obtain ⟨t,ht⟩ := exists_ne (1 : C.activeSeries.slotType i)
    obtain ⟨g,_,hg⟩ := FactorTests.one_coordinate i C.selectedRead_onto t
    by_contra hn
    apply ht
    rw [← hg]
    apply (C.selectedFactor i).trivial_of_conj _ _ (C.selected_conj i g)
      (C.power_faithful i.1.val)
    intro A
    apply C.native_injective i.1.val.val
    apply LinearMap.restrictScalars_injective (ZMod p)
    rw [← C.selected_compute i g]
    exact by_contra fun h => hn ⟨_,⟨A,rfl⟩,g,h⟩

theorem selected_detector : Nonempty (Detects C.selectedAction C.selectedRead) := by
  have := C.nontrivial
  have := C.selected_simple
  exact FactorTests.detector C.selected_actions C.selectedRead_onto

end GI.Vector.Affine.Frame.Chief
