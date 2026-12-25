module

public import GIReduce.LogSquared.Coordinates.NativeFamily
public import GITheory.Vector.Source.Permutation.Minimum

@[expose] public section

/-!
# Certificates for retained copies without rescanning the orbit
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

variable (O : SlotOrbit C.activePerm)

omit [DecidableEq P] in
def toRepresentative : C.movingType i ≃* C.movingType (O.embed (O.kind i)) :=
  C.movingAt (O.transport i) i _ (O.kind_target i)

open GI.Simple

theorem classify (hi : ¬compress C i) (hr : (moving C O c main).rows i = none) :
    (outcome C (O.embed (O.kind i)) = none ∧
     Nat.card (C.movingType i) ≤ minIndex (C.movingType i) ^ orderPower) ∨
    let j := O.embed (O.kind i)
    ∃ a, outcome C j = some a ∧ a.1.val.p = p ∧
      (p ^ a.1.val.a) ^ a.1.val.m ≤ minIndex (C.movingType i) ^ 16 ∧
      Nonempty (C.movingType i ≃* C.movingType j) ∧
      (let _ := C.factorEq j
       Ready (table C j).all a) := by
  let e := toRepresentative C i O
  have hr' := retained C O c main i hi hr
  cases he : outcome C (O.embed (O.kind i)) with
  | none =>
    refine .inl ⟨rfl,?_⟩
    rw [Nat.card_congr e.toEquiv, minIndex_congr e]
    rcases hr' with h|⟨a,ha,_⟩
    · exact h (embeds_minIndex _)
    · rw [he] at ha
      contradiction
  | some a =>
    have hp : a.1.val.p = p := by
      by_contra hn
      have hn' : ¬compress C (O.embed (O.kind i)) := by
        rw [← O.kind_target]
        exact mt (stable C i _).mp hi
      have h := (moving_iff C O c main i).mpr ((refine_iff C _).mpr ⟨hn',a,he,hn⟩)
      rw [hr] at h
      contradiction
    have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
    have hv := outcome_some C _ c main he
    have hb := hv.1.2.2.vectors (embeds_minIndex _)
    rw [PowerCode.size,hp,← minIndex_congr e] at hb
    exact .inr ⟨a,he,hp,hb,⟨e⟩,hv⟩

end Native
end

end GI.LogSquared.Coordinates

