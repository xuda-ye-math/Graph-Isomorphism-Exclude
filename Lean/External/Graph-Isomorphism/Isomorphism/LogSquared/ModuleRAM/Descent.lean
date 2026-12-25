module

public import Isomorphism.LogSquared.ModuleRAM.Inside

@[expose] public section

/-! # At most one restriction for each strict drop in dimension -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

structure Positive where
  x : Action
  pos : 0 < x.frame.dimension

namespace Positive

variable (v : Positive)

def child : Decision v.x.frame → Positive
  | .inl C => ⟨v.x.inside C,C.lower_pos⟩
  | .inr _ => v

def next := v.child (v.x.frame.select v.pos)

def size := v.x.p + v.x.frame.width + v.x.gens.length + 2

theorem size_mono : v.next.size ≤ v.size := by
  unfold next
  cases v.x.frame.select v.pos with
  | inr => exact le_rfl
  | inl C =>
    change v.x.p + C.lower.width + v.x.gens.length + 2 ≤ _
    unfold size
    have := C.lower_width
    omega

theorem short : v.x.input.length ≤ v.size^16 := by
  apply v.x.short
  · unfold size; omega
  · unfold size; omega
  · unfold size; omega
  · unfold size; omega

theorem small (k : ℕ) : (next^[k] v).x.input.length ≤ v.size^16 := by
  have le : (next^[k] v).size ≤ v.size := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (size_mono _).trans ih
  exact (short _).trans (Nat.pow_le_pow_left le 16)

theorem succeeds (k : ℕ) (h : v.x.frame.dimension ≤ k) : v.x.Found (next^[k] v).x.basis := by
  induction k generalizing v with
  | zero => exact (v.pos.not_ge h).elim
  | succ k ih =>
    have step : ∀ y : Decision v.x.frame, y = v.x.frame.select v.pos →
        v.x.Found (next^[k] (v.child y)).x.basis := by
      rintro (C|s) e
      · refine v.x.lift C (ih (v.child (.inl C)) ?_)
        exact Nat.le_of_lt_succ (C.lower_lt.trans_le h)
      have fixed : next v = v := by rw [next,← e]; rfl
      change v.x.Found (next^[k] v).x.basis
      rw [Function.iterate_fixed fixed]
      exact v.x.whole v.pos s.down
    rw [Function.iterate_succ_apply]
    exact step _ rfl

end Positive

end GI.LogSquared.ModuleTest
end
