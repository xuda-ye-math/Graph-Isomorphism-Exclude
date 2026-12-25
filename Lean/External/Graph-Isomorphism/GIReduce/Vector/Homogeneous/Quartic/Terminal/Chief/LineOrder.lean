module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.PlaneAction

@[expose] public section

/-!
# Indexing all nonmoving factors

An elementary factor of dimension m has m^4 line indices. A factor
of dimension one contributes the unique index, even if the corresponding
chief section is perfect. No split is performed in that case.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open Decompose.Effective FourthPower

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief) (j : C.otherSlots)

def lineCount := C.nativeDim j.val ^ 4

instance lineCount_ne : NeZero (C.lineCount j) :=
  ⟨pow_ne_zero _ (C.native_nonzero j.val)⟩

theorem lineCount_eq (W : C.NativeLines j) :
    C.lineCount j = Fintype.card W.I := by
  have h := finrank_eq_card_basis W.b
  change finrank N.powerBase.K
    (Space N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K)) = _ at h
  rw [FourthPower.dimension,finrank_pi,Fintype.card_fin] at h
  exact h

theorem planeRows_length (ha : 2 ≤ C.nativeDim j.val) :
    C.lineCount j = (C.planeRows j ha).length := by
  rw [C.lineCount_eq j (C.planeBasis j ha),
    ← Fintype.card_congr (C.planeOrder j ha),Fintype.card_fin]

def atPlane (ha : 2 ≤ C.nativeDim j.val) :
    Fin (C.lineCount j) ≃ Fin (C.planeRows j ha).length :=
  finCongr (C.planeRows_length j ha)

def numbered : Σ W : C.NativeLines j, Fin (C.lineCount j) ≃ W.I :=
  if ha : 2 ≤ C.nativeDim j.val then
    ⟨C.planeBasis j ha,(C.atPlane j ha).trans (C.planeOrder j ha)⟩
  else
    let W := (C.lines_possible j).some
    ⟨W,(finCongr (C.lineCount_eq j W)).trans (Fintype.equivFin _).symm⟩

open scoped Classical

def testLine (g : N.G) (i k : Fin (C.lineCount j)) : Bool :=
  if ha : 2 ≤ C.nativeDim j.val then
    (moves N.ambientRows (ambientAction N g)
      ((C.planeRows j ha).get (C.atPlane j ha i))
      ((C.planeRows j ha).get (C.atPlane j ha k))).run arithmetic
  else true

set_option maxHeartbeats 800000 in
theorem testLine_spec (g : N.G) (i k : Fin (C.lineCount j)) :
    C.testLine j g i k = true ↔
      (C.numbered j).1.labels.act ((C.numbered j).2 i) g = (C.numbered j).2 k := by
  by_cases ha : 2 ≤ C.nativeDim j.val
  · rw [testLine,dite_eq_left ha,numbered,dite_eq_left ha]
    exact C.plane_test j g ha _ _
  · rw [testLine,dite_eq_right ha]
    have he : C.lineCount j = 1 := by
      have hn := C.native_nonzero j.val
      rw [lineCount,show C.nativeDim j.val = 1 by omega,one_pow]
    have h : Fintype.card (C.numbered j).1.I = 1 :=
      (C.lineCount_eq j _).symm.trans he
    have := Fintype.card_le_one_iff_subsingleton.mp h.le
    exact iff_of_true rfl (Subsingleton.elim _ _)

end GI.Vector.Affine.Frame.Chief
