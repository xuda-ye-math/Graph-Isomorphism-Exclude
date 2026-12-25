module

public import GIReduce.LogSquared.Coordinates.SelectedLines
public import GIReduce.LogSquared.Coordinates.ChosenAnswer
public import GIReduce.LogSquared.Coordinates.ReadySeed
public import GIReduce.LogSquared.Coordinates.SlotTensor

@[expose] public section

/-! # Factor the actual linear response through the selected nonzero covector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

open Module GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
variable (c : CoverFacts) (main : GI.CFSG)


def slotSeed (f : refineSlot C i = true) : Dual N.powerBase.K (C.movingSpace i) := by
  let _ := C.factorEq i
  let _ := C.fieldEquality
  exact Readout.readySeed (C.movingAut_full i) (sourceLists C i main) c
    (chosenAnswer C i f) (outcome_some C i c main (chosenSome C i f))

theorem slot_seed (f : refineSlot C i = true) (tag : (chosenAnswer C i f).2 = .sl) :
    TensorIndex.FromSeed (SlotFrame.projective C i main)
      ((C.activeGenerators i).map (C.movingAut i).rangeRestrict)
      (slotSeed C i c main f) ((SlotFrame.size C i)^42) (selectedLines C i c main f).val := by
  let a := chosenAnswer C i f
  have he := chosenSome C i f
  have hp : a.1.val.p ≠ p := chosenOther C i f
  let K := AlgebraicClosure N.powerBase.K
  have : CharP N.powerBase.K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) N.powerBase.K).injective p
  have : CharP K p :=
    charP_of_injective_algebraMap (algebraMap N.powerBase.K K).injective p
  have hn : (a.1.val.p : K) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff K p _).mp hz
    exact hp ((a.1.fits.2.1.eq_one_or_self_of_dvd p hd).resolve_left
      (Fact.out (p := p.Prime)).ne_one).symm
  have hd : 2 ≤ finrank N.powerBase.K (C.movingSpace i) := by
    rw [finrank_pi,Fintype.card_fin]
    exact (C.refinement_degree i).1
  let _ := C.factorEq i
  have ha : Ready (table C i).all a := outcome_some C i c main he
  let _ := C.fieldEquality
  exact Readout.ready_seed (C.movingAut_full i) (absolute C i main K) hd
    (sourceLists C i main) c main a ha hn tag

end GI.LogSquared.Coordinates.Native
end
