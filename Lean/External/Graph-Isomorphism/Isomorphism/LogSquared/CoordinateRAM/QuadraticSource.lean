module

public import Isomorphism.LogSquared.CoordinateRAM.QuadraticTrial

@[expose] public section

/-! # Identify the orthogonal output on the active slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
open GI.RAM.First.Quartic.Inflation.Affine
open ModelPlay

open Module

theorem quadraticSource (z : ChiefJob) (i : z.D.activeSlots) (ok : refineSlot z.D i = true)
    (fst : TensorPlay.firstBit (markAt z i ok) = true)
    (snd : TensorPlay.nextBit (markAt z i ok) = true) :
    let _ := z.D.factorEq i
    let _ := z.D.fieldEquality
    let a := chosenAnswer z.D i ok
    Recognized.QuadSource (z.D.movingAut_full i) (sourceLists z.D i z.main)
      (table z.D i).all (Format.ofTrial a.1) a.1.val.m (markAt z i ok)
      (selectedLines z.D i z.covers z.main ok).val := by
  let _ := z.D.factorEq i
  let _ := z.D.fieldEquality
  let a := chosenAnswer z.D i ok
  let K := AlgebraicClosure z.N.powerBase.K
  have : CharP z.N.powerBase.K z.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod z.p) z.N.powerBase.K).injective z.p
  have : CharP K z.p :=
    charP_of_injective_algebraMap (algebraMap z.N.powerBase.K K).injective z.p
  have hn : (a.1.val.p : K) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff K z.p _).mp hz
    exact chosenOther z.D i ok ((a.1.fits.2.1.eq_one_or_self_of_dvd z.p hd).resolve_left
      (Fact.out (p := z.p.Prime)).ne_one).symm
  have hd : 2 ≤ finrank z.N.powerBase.K (z.D.movingSpace i) := by
    rw [finrank_pi,Fintype.card_fin]
    exact (z.D.refinement_degree i).1
  have ha : Ready (table z.D i).all a := outcome_some z.D i z.covers z.main (chosenSome z.D i ok)
  have eq : (selectedLines z.D i z.covers z.main ok).val =
      (Readout.ready (z.D.movingAut_full i) (absolute z.D i z.main K) hd
        (sourceLists z.D i z.main) z.covers z.main a ha hn).val := rfl
  dsimp only
  rw [eq]
  exact Recognized.quadAnswer (z.D.movingAut_full i) (sourceLists z.D i z.main)
    (table z.D i).all (absolute z.D i z.main K) hd z.covers z.main a ha hn fst snd

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
