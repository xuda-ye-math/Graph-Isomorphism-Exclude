module

public import GIReduce.Bound.Ordinary.Elementary.Screen
public import GIReduce.Bound.Ordinary.Elementary.Cases

@[expose] public section

/-!
# Classification and restoration charges

Count candidate words of two capped orbit traversals, the Schreier
list, the row operations of the principal test, chief rounds and
their sections, the lifted kernel list, generator actions in the
kernel test and the uncompressed answer after top pullback. These
are structural counts with group and coordinate services separate.
-/

namespace GI.Vector.Affine

open GI.Faithful GI.FiniteAlgebra GI.Tables

variable {p d m s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Frame

def orbitFee (N : Frame.{0,0} p P d) (c : ℕ) :=
  2 * (c * ((c+1) * (1+2*N.gens.length))) + c * (2*N.gens.length)

def originFee (N : Frame.{0,0} p P d) :=
  RowProgram.solveUnits N.coords.gens.length (N.gens.length*N.coords.tests.length)

def liftFee (N : Frame.{0,0} p P d) (m : ℕ) :=
  let n := Fintype.card P
  (N.gens.length + (m+n)*(n+m)) + n^2*N.coords.gens.length + (m*m + n^2)

theorem origin_units (x : Job N) : RowProgram.units x.test ≤ N.originFee := x.test_units

theorem orbit_units (x : Job N) (c : ℕ) : x.probes c + c*(2*N.gens.length) ≤ N.orbitFee c :=
  Nat.add_le_add_right (x.probes_bound c) _

theorem lifted_units [DecidableEq P] (f : N.G →* Perm m) :
    (N.lifts f).kernel.length ≤
      N.gens.length + (m+Fintype.card P)*(Fintype.card P+m) :=
  Lifts.kernelList_length _ _ N.numberedDomain.faithful _ _

variable (h : N.Bounds s)
include h

theorem orbit_fee : N.orbitFee (projectedCap d s) ≤ projectedCap d s ^ 19 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs := h.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have h₁ := Size.one (by omega : 1 ≤ projectedCap d s)
  have hc := Size.one (le_refl (projectedCap d s))
  have hg := Size.mul (Size.one h₂) (h.gens.trans (Nat.pow_le_pow_left hx _))
  exact Size.plus h₂ (Size.mul (Size.one h₂)
    (Size.mul hc (Size.mul (Size.plus h₂ hc h₁) (Size.plus h₂ h₁ hg)))) (Size.mul hc hg)

theorem origin_fee : N.originFee ≤ projectedCap d s ^ 28 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs := h.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have hw := h.width.trans (Nat.pow_le_pow_left hx 6)
  have hg := h.gens.trans (Nat.pow_le_pow_left hx _)
  have hc := Size.plus h₂ ((le_max_left _ _).trans hw)
    (Size.one (by omega : 1 ≤ projectedCap d s))
  have ht := Size.mul hg ((le_max_right _ _).trans hw)
  exact Size.plus h₂ (Size.mul
    (Size.plus h₂ (Size.mul (Size.one (by omega : 5 ≤ projectedCap d s)) hc)
      (Size.one (by omega : 3 ≤ projectedCap d s))) ht)
    (Size.plus h₂ (Size.mul (Size.one h₂) hc) (Size.one h₂))

theorem lift_fee (hm : m ≤ s^6) : N.liftFee m ≤ projectedCap d s ^ 20 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs := h.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have hP := h.degree.trans (Nat.pow_le_pow_left hx _)
  have hM := hm.trans (Nat.pow_le_pow_left hx _)
  have ht := (le_max_left _ _).trans (h.width.trans (Nat.pow_le_pow_left hx _))
  have hg := h.gens.trans (Nat.pow_le_pow_left hx _)
  have hq := Nat.pow_le_pow_left hP 2
  rw [← pow_mul] at hq
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ hg
    (Size.mul (Size.plus h₂ hM hP) (Size.plus h₂ hP hM))) (Size.mul hq ht))
    (Size.plus h₂ (Size.mul hM hM) hq)

end Frame
end GI.Vector.Affine
