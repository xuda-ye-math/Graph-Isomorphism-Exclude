module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.State

@[expose] public section

/-!
# Size changes at a single structural operation

A charged operation may keep copies of the old cover, build a
compact presentation from retained parts, or reset the action.
All three alternatives have the same constant growth bound.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

variable {A : ℕ} {x y : State}

structure Growth (A : ℕ) (x y : State) : Prop where
  mass : y.mass ≤ GI.CFSG.Scale.massGrowth * x.mass
  domain : y.topDomain ≤ 2 * x.weight A
  parts : y.volume ≤ GI.CFSG.Scale.massGrowth * x.volume ∨ y.width ≤ 2 * x.weight A
  cover : y.cover ≤ GI.CFSG.Scale.massGrowth * x.cover ∨ y.cover ≤ y.topDomain + y.volume ∨
          y.cover ≤ 2 * x.weight A

namespace Growth

open GI.CFSG.Scale

variable (h : Growth A x y)
include h

theorem weight : y.weight A ≤ GI.CFSG.Scale.weightGrowth * x.weight A := by
  have hm := Nat.mul_le_mul_left A h.mass
  rw [mul_left_comm] at hm
  have hd := h.domain
  have hx : 1 ≤ x.weight A := by unfold State.weight; omega
  have hk := Nat.mul_le_mul_right (x.weight A) massGrowth_ge
  have hh := hm.trans (Nat.mul_le_mul_left massGrowth
    (show A * x.mass ≤ x.weight A by unfold State.weight; omega))
  rw [← weightGrowth_eq, mul_assoc]
  change y.topDomain + 2 + A * y.mass ≤ _
  omega

theorem volume (hA : 0 < A) : y.volume ≤ GI.CFSG.Scale.weightGrowth * x.cost A := by
  rcases h.parts with hp | hp
  · exact hp.trans (Nat.mul_le_mul (by rw [← weightGrowth_eq]; omega) (x.volume_le A))
  have hm := h.mass.trans (Nat.mul_le_mul_left _ (x.mass_le A hA))
  apply (Nat.mul_le_mul hp hm).trans
  rw [mul_mul_mul_comm,← pow_two,weightGrowth_eq]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem cover_bound (hA : 0 < A) : y.cover ≤ GI.CFSG.Scale.coverGrowth * x.cost A := by
  have hc := x.size_le A
  have hw := x.weight_le A
  have hd := h.domain
  have hv := h.volume hA
  have hmin : 2 ≤ weightGrowth := by rw [← weightGrowth_eq]; have := massGrowth_ge; omega
  have hlo := Nat.mul_le_mul_right (x.cost A) hmin
  rw [← coverGrowth_eq, mul_assoc]
  rcases h.cover with h0 | h0 | h0
  · rw [← mul_assoc]
    exact h0.trans (Nat.mul_le_mul (by rw [← weightGrowth_eq]; omega) (by omega))
  · omega
  · omega

theorem cost (hA : 0 < A) : y.cost A ≤ 2^GI.CFSG.Scale.mixedBits * x.cost A := by
  have hw := Nat.pow_le_pow_left h.weight 2
  rw [Nat.mul_pow] at hw
  have hs : (x.weight A)^2 ≤ x.cost A := Nat.le_add_left _ _
  have hv := Nat.add_le_add (h.cover_bound hA) (h.volume hA)
  rw [← add_mul] at hv
  have hmin : 3 ≤ weightGrowth := by rw [← weightGrowth_eq]; have := massGrowth_ge; omega
  have hcoef : coverGrowth + weightGrowth ≤ weightGrowth^2 := by
    rw [← coverGrowth_eq, pow_two]
    have := Nat.mul_le_mul_right weightGrowth hmin
    omega
  rw [← growth_square, mul_assoc, two_mul]
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_right _ hcoef))
    (hw.trans (Nat.mul_le_mul_left _ hs))

end Growth

/-- Vector-to-vector transfers can recur for many steps between
consecutive rank drops, so they require genuine non-growth. -/
structure Transfer (x y : State) : Prop where
  mass : y.mass ≤ x.mass
  domain : y.topDomain ≤ x.topDomain
  width : y.width ≤ x.width
  cover : y.cover ≤ x.cover

theorem Transfer.cost (h : Transfer x y) (A : ℕ) : y.cost A ≤ x.cost A := by
  apply Nat.add_le_add (Nat.add_le_add h.cover (Nat.mul_le_mul h.width h.mass))
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_right h.domain 2)
    (Nat.mul_le_mul_left A h.mass)) _

end Mixed

end GI.Faithful.Ordinary.Frame
