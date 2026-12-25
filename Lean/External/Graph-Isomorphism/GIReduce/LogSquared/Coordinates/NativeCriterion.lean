module

public import GIReduce.LogSquared.Coordinates.NativeLetters

@[expose] public section

/-!
# Refine precisely when the selected characteristic differs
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

def refineSlot : Bool :=
  if compress C i then false else
    match outcome C i with
    | none => false
    | some a => decide (a.1.val.p ≠ p)

theorem refine_iff : refineSlot C i = true ↔
    ¬ compress C i ∧ ∃ a, outcome C i = some a ∧ a.1.val.p ≠ p := by
  unfold refineSlot
  split
  · simp [*]
  · cases outcome C i <;> simp [*]

/-- Retained, uncompressed slots carry a certificate relative to their
original simple factor, before a coordinate stabilizer is taken. -/
def Residual : Prop :=
  Cheap (C.movingType i) ∨
    ∃ a, outcome C i = some a ∧ a.1.val.p = p ∧
      (let _ := C.factorEq i
       Ready (table C i).all a)

theorem residual (c : CoverFacts) (main : GI.CFSG)
    (hs : ¬ compress C i) (hr : refineSlot C i ≠ true) : Residual C i := by
  cases he : outcome C i with
  | none =>
    rcases outcome_none C i main he with h|h
    · exact .inl h
    · exact .inl (small_alt C i hs h)
  | some a =>
    have hp : a.1.val.p = p := by
      by_contra hn
      exact hr ((refine_iff C i).mpr ⟨hs,a,he,hn⟩)
    exact .inr ⟨a,he,hp,outcome_some C i c main he⟩

theorem vector_size (c : CoverFacts) (main : GI.CFSG) {a}
    (he : outcome C i = some a) : (a.1.val.p ^ a.1.val.a) ^ a.1.val.m ≤ d^16 := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have h := (outcome_some C i c main he).1.2.2.vectors (C.moving_embeds i)
  rwa [PowerCode.size] at h

end Native
end

end GI.LogSquared.Coordinates

