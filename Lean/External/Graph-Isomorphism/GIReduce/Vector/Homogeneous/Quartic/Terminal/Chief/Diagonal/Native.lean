module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Block
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Change
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Ambient

@[expose] public section

/-!
# A native projector for every ordered row

The only factors are the fourth-power operators of the nonmoving
slots. Their product in list order is the prescribed complementary
projector after identifying the original and extended tensor spaces.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates Decompose.Effective
open FourthPower

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

def localUnit (j : C.otherSlots) (i : Fin (C.lineCount j)) :
    End N.powerBase.K (Space N.powerBase.K (Fin (C.nativeDim j.val) → N.powerBase.K)) :=
  Decompose.Units.matrix (C.indexedLines j).b (C.lineKeys j i) (C.lineKeys j i)

def localBlock (j : C.otherSlots) (i : Fin (C.lineCount j)) : End N.powerBase.K N.Fourth :=
  onFourth (C.nativeMap j.val) (C.localUnit j i)

def diagonal (r : Fin C.lineRows.length) : End N.powerBase.K N.Fourth :=
  (C.lineSlots.map fun j => C.localBlock j (C.lineRows.get r j)).prod

theorem localBlock_conj (j : C.otherSlots) (i : Fin (C.lineCount j)) :
    LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (C.localBlock j i) =
      onFourth ((C.refined N.powerBase.K).f (.inr j)) (C.localUnit j i) :=
  Decompose.Diagonal.native_fourth (C.nativeMap j.val) (C.localUnit j i)

open Join.Quartic

theorem diagonal_conj (r : Fin C.lineRows.length) :
    LinearEquiv.conjAlgEquiv N.powerBase.K N.fourthExtension (C.diagonal r) =
      C.projector C.indexedLines C.lineSlots C.lineSlots_spec C.lineKeys r := by
  let S := C.refined N.powerBase.K
  let a := labelOrder (π := C.activePerm) S C.indexedLines C.lineKeys
    C.lineSlots C.lineSlots_spec r
  rw [diagonal,map_list_prod,List.map_map]
  refine Eq.trans ?_ (Decompose.Diagonal.block (π := C.activePerm) S C.indexedLines a
    C.lineSlots C.lineSlots_spec)
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  exact C.localBlock_conj j (C.lineRows.get r j)

theorem diagonal_extend (r : Fin C.lineRows.length) (v : N.Fourth) :
    FourthPower.extend N.powerBase.K N.powerBase.K N.V (C.diagonal r v) =
      C.projector C.indexedLines C.lineSlots C.lineSlots_spec C.lineKeys r
        (FourthPower.extend N.powerBase.K N.powerBase.K N.V v) := by
  have h := LinearMap.congr_fun (C.diagonal_conj r) (N.fourthExtension v)
  change N.fourthExtension (C.diagonal r (N.fourthExtension.symm (N.fourthExtension v))) = _ at h
  rw [LinearEquiv.symm_apply_apply,N.fourthExtension_apply,N.fourthExtension_apply] at h
  exact h

end GI.Vector.Affine.Frame.Chief

