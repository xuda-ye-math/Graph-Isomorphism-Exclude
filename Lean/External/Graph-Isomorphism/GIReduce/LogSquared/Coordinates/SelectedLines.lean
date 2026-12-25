module

public import GIReduce.LogSquared.Coordinates.ReadInputs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # Return the actual fourth-power forms of the selected recognition trial -/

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

def selectedLines (h : refineSlot C i = true) :
    {s // FourthLines (fixed C i).toProjectiveRight s} := by
  have success : (outcome C i).isSome := by
    obtain ⟨_,a,he,_⟩ := (refine_iff C i).mp h
    rw [he]
    rfl
  let a := (outcome C i).get success
  have he : outcome C i = some a := (Option.some_get _).symm
  have hp : a.1.val.p ≠ p := by
    obtain ⟨_,b,hb,hp⟩ := (refine_iff C i).mp h
    exact (Option.some.inj (hb.symm.trans he)) ▸ hp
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
  let r := Readout.ready (C.movingAut_full i) (absolute C i main K) hd
    (sourceLists C i main) c main a ha hn
  exact ⟨r.val,(represented C i main).fourth r.property⟩

end GI.LogSquared.Coordinates.Native
end
