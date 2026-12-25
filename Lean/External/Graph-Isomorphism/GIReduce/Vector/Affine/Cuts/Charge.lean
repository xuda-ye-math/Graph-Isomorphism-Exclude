module

public import GIReduce.Vector.Affine.Cuts.Select
public import GIReduce.Vector.Affine.Descent.Leaf

@[expose] public section

/-!
# Structural charges for the cut selector

Reserve an operator sweep for each generator move in each saturation
round, one coefficient test for each radical stage and basis direction,
the commutant system, and bounds for all centralizer and twist systems.
The scalar cuts and final solve, power and norm requests are reserved
even on earlier exits. These are structural counts. They do not charge
arithmetic inside elimination, determinant or norm algorithms.
-/

noncomputable section

namespace GI.Vector.Affine

open GI.Faithful GI.Faithful.Inflated GI.Tables GI.FiniteAlgebra

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

def Frame.cutCharge :=
  let m := N.opData.dimension
  let n := N.coords.endomorphisms.dimension
  (N.action.opMoves N.gens).length * (N.action.opTests N.coords).length +
    m*m + m*n + (n*n*n + n*n*n) + p*(n*n) + 8

theorem Frame.charge_le (h : N.Envelope k s) : N.cutCharge ≤ projectedCap d s ^ 40 := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs := h.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have hp : p ≤ projectedCap d s := by
    have he := Binary.succ_le_pow d
    have hw : 2^d ≤ (Scales.mk d).F := (Scales.mk d).W_le_F
    exact h.characteristic.trans ((Nat.le_succ _).trans (he.trans
      (hw.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < s)))))
  have hw := h.width.trans (Nat.pow_le_pow_left hx 6)
  have hsq := Nat.pow_le_pow_left hw 2
  rw [← pow_mul] at hsq
  have hm := N.algebraSize.trans hsq
  have hn := N.commutantSize.trans hsq
  have hg := h.gens.trans (Nat.pow_le_pow_left hx 12)
  have ht : (N.action.opTests N.coords).length ≤ projectedCap d s ^ 12 := by
    rw [N.action.opTests_length]
    exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
      ((sq N.width).symm.le.trans hsq)
  have hr := Size.mul (Size.mul hn hn) hn
  rw [Frame.cutCharge,N.action.opMoves_length]
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.mul (Size.add h₂ hg hg) ht) (Size.mul hm hm)) (Size.mul hm hn))
    (Size.add h₂ hr hr)) (Size.mul (Size.one hp) (Size.mul hn hn)))
    (Size.one (by omega : 8 ≤ projectedCap d s))

def selector (d k : ℕ) : Selector d k where
  run N _ hn := (N.select hn,N.cutCharge)

theorem selector_priced (d k : ℕ) : (selector d k).Priced 40 :=
  fun N h _ => N.charge_le h

theorem affine_priced {a b c : ℕ} (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a)
    (A : LinearSolver d k) (hc : E.algorithm.Priced c) (ha : A.Priced b) :
    (procedures E H (selector d k) A).solver.Priced (7 + max 40 (leafPower a k c b)) :=
  solver_priced E H _ A hc (selector_priced d k) ha

end GI.Vector.Affine
