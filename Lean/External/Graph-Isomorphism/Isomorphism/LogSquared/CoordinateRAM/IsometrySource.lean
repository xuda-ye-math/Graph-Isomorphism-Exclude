module

public import Isomorphism.LogSquared.CoordinateRAM.UnitaryTrial
public import Isomorphism.LogSquared.CoordinateRAM.LinearInstalled

@[expose] public section

/-! # Recover the search certificate on the actual selected lists of the chief slot -/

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

theorem isometrySource (z : ChiefJob) (i : z.D.activeSlots) (ok : refineSlot z.D i = true) :
    let _ := z.D.factorEq i
    let _ := z.D.fieldEquality
    let a := chosenAnswer z.D i ok
    let B := Format.ofTrial a.1
    let t := (selectedLines z.D i z.covers z.main ok).val
    (a.2 = .sp → Recognized.SpSource (z.D.movingAut_full i) (sourceLists z.D i z.main)
      (table z.D i).all (SlotFrame.display z.D i) B (a.1.val.m/2) t) ∧
    (a.2 = .su → Recognized.SuSource (z.D.movingAut_full i) (sourceLists z.D i z.main)
      (table z.D i).all (SlotFrame.display z.D i) B a.1.val.m (a.1.val.p^(a.1.val.a/2)) t) := by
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
  exact ⟨Recognized.spAnswer (z.D.movingAut_full i) (sourceLists z.D i z.main) (table z.D i).all
      (SlotFrame.display z.D i) (absolute z.D i z.main K) hd z.covers z.main rfl rfl a ha hn,
    Recognized.suAnswer (z.D.movingAut_full i) (sourceLists z.D i z.main) (table z.D i).all
      (SlotFrame.display z.D i) (absolute z.D i z.main K) hd z.covers z.main rfl rfl a ha hn⟩

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
