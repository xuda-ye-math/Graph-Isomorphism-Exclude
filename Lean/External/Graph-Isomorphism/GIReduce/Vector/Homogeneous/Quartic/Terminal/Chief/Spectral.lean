module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Matrices
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.AmbientPlane
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.RefinedLines

@[expose] public section

/-!
# Ambient spectral rows for a nonsingleton elementary slot

The transversal, scalar basis, and basis of the ambient space have all
been fixed. The splitting algorithm uses the resulting matrix entries.
The line basis on the tensor factor is only a certificate of the output.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module GI.FiniteAlgebra GI.ChiefStep GI.Vector.Coordinates
open Decompose Decompose.Effective Decompose.Effective.Spectrum

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)

def ambientRows : List N.ambientIndex :=
  List.finRange (ExtensionRows.select N.powerBase.K N.coords.gens).length

theorem ambientRows_spec : Listing N.ambientRows :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

namespace Chief

variable {N} (C : N.Chief) (j : C.otherSlots) (ha : 2 ≤ C.nativeDim j.val)

def profiles :=
  letI : Fact (Nat.minFac (C.nativeDim j.val ^ 2)).Prime := ⟨(C.section_exponent j ha).1⟩
  family N.ambientRows (Nat.minFac (C.nativeDim j.val ^ 2)) (C.slotMatrix j.val ha)

def pairsOfSlots := C.slotOrder j.val ×ˢ C.slotOrder j.val

open scoped Classical

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

set_option maxHeartbeats 750000 in
theorem split_spec [Nontrivial N.V] :
    ∃ (span : rowSpan N.powerBase.K
        ((C.pairsOfSlots j).map (item (C.profiles j ha))) = ⊤)
      (comm : (Set.range (C.profiles j ha)).Pairwise Commute),
    let q := split (C.profiles j ha) (C.pairsOfSlots j)
      ((N.ambientRows ×ˢ N.ambientRows) ×ˢ (N.ambientRows ×ˢ N.ambientRows))
      N.ambientRows_spec.prod.prod span (Coordinates.fromBasis C.scalarBasis) comm
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    ∃ (W : C.NativeLines j) (e : Fin ans.length ≃ W.I),
      ∀ i, ans.get i = LinearMap.toMatrixAlgEquiv (fourBasis N.ambientBasis)
        (FourthPower.onFourth (C.nativeMap j.val) (Units.matrix W.b (e i) (e i))) := by
  let _ : Fintype (C.quotientSlot j.val) := Fintype.ofFinite _
  have : Fact (Nat.minFac (C.nativeDim j.val ^ 2)).Prime := ⟨(C.section_exponent j ha).1⟩
  have hx : Listing (C.slotOrder j.val) := ChiefSection.Order.listing _ _ _ _
  obtain ⟨sp,comm,nd,⟨W,e,he⟩,_⟩ := chief_ambient
    (C.nativeAction j.val ha) (C.step j.val) (C.native_injective j.val)
    (C.section_model j ha) N.ambientBasis (C.slotMatrix j.val ha)
    (C.slotMatrix_project j.val ha) (C.slotOrder j.val) hx N.ambientRows N.ambientRows_spec
    (Coordinates.fromBasis C.scalarBasis)
  obtain ⟨B,r,_,hm,_⟩ := C.refineLines_order j (C.nativeAction_motion j.val ha) W e
  refine ⟨sp,comm,nd,B,r,fun i => ?_⟩
  exact (he i).trans (congrArg (fun X => LinearMap.toMatrixAlgEquiv (fourBasis N.ambientBasis)
    (FourthPower.onFourth (C.nativeMap j.val) X)) (hm i i).symm)

variable [Nontrivial N.V]

def planeSplit :=
  split (C.profiles j ha) (C.pairsOfSlots j)
    ((N.ambientRows ×ˢ N.ambientRows) ×ˢ (N.ambientRows ×ˢ N.ambientRows))
    N.ambientRows_spec.prod.prod (C.split_spec j ha).choose
    (Coordinates.fromBasis C.scalarBasis) (C.split_spec j ha).choose_spec.choose

def planeRows := (C.planeSplit j ha).run RowProgram.service

theorem planeRows_spec :
    (C.planeRows j ha).Nodup ∧
    ∃ (W : C.NativeLines j) (e : Fin (C.planeRows j ha).length ≃ W.I),
      ∀ i, (C.planeRows j ha).get i = LinearMap.toMatrixAlgEquiv (fourBasis N.ambientBasis)
        (FourthPower.onFourth (C.nativeMap j.val) (Units.matrix W.b (e i) (e i))) :=
  (C.split_spec j ha).choose_spec.choose_spec

def planeBasis := (C.planeRows_spec j ha).2.choose

def planeOrder : Fin (C.planeRows j ha).length ≃ (C.planeBasis j ha).I :=
  (C.planeRows_spec j ha).2.choose_spec.choose

theorem planeRows_get (i : Fin (C.planeRows j ha).length) :
    (C.planeRows j ha).get i = LinearMap.toMatrixAlgEquiv (fourBasis N.ambientBasis)
      (FourthPower.onFourth (C.nativeMap j.val) (Units.matrix (C.planeBasis j ha).b
        (C.planeOrder j ha i) (C.planeOrder j ha i))) :=
  (C.planeRows_spec j ha).2.choose_spec.choose_spec i

end Chief
end GI.Vector.Affine.Frame
