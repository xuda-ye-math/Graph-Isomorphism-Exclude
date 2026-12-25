module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairHit
public import Isomorphism.LogSquared.CoordinateRAM.PointRetainedSize

@[expose] public section

/-! # Read the actual pairing of a retained heavy slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical



set_option maxHeartbeats 500000 in
theorem retained_pair (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i)
    (heavy : Cutoff.threshold N.action.weight ≤ weightAt C i O) :
    chartPair (retainedPick c main O i hi he).chart = selectedPair C i := by
  cases ho : outcome C (O.embed (O.kind i)) with
  | none =>
    unfold weightAt at heavy
    rw [ho] at heavy
    exact absurd heavy (Row.one_light _).not_ge
  | some a =>
    unfold retainedPick
    rw [option_some _ _ ho,on_eq]
    have hp : a.1.val.p = p := by
      rcases classify C i c main O hi.1 hi.2 with ⟨hz,_⟩ | ⟨b,hb,hb',_⟩
      · simp [ho] at hz
      · exact (Option.some.inj (hb.symm.trans ho)) ▸ hb'
    have hw : weightAt C i O = a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) := by
      unfold weightAt; rw [ho]
    have e : selectedPair C (O.embed (O.kind i)) =
        MatchPlay.trialPair a.1 a.2 := by
      unfold selectedPair
      rw [ho]
    exact (hitPair c main he ho hp hw.symm).trans
      (e.symm.trans (congrArg (selectedPair C) he))

theorem transport_pair {T U : Type} [g : Group T] [h : Group U] {r s : ℕ}
    {A : LinearChart T r} {B : LinearChart U s}
    (e : T = U) (eq : HEq g h) (w : r = s) (p : HEq A B) :
    chartPair A = chartPair B := by
  subst U s
  obtain rfl := eq_of_heq eq
  obtain rfl := eq_of_heq p
  rfl

theorem plain_pair (a : Whole C c main O)
    (heavy : Cutoff.threshold N.action.weight ≤ weightAt C (O.embed (O.kind a.val)) O) :
    chartPair (Row.wholePick c main O a).chart =
      selectedPair C (O.embed (O.kind a.val)) := by
  have hk := (kept_stable C a.val c main O (O.transport a.val)).mpr a.property
  rw [O.kind_target] at hk
  have e := retained_pair c main O _ hk (congrArg O.embed (O.kind_embed _)) heavy
  exact e

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
