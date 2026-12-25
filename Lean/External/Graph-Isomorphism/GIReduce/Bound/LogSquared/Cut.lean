module

public import GIReduce.Bound.LogSquared.Passes

@[expose] public section

/-!
# A parameter-polynomial terminal cut

The original partition and its action are unchanged. Reprice the actual
logarithmic order certificate before it is weakened to the record scale.
-/

namespace GI.LogSquared
open GI.Faithful GI.Bound GI.Service GI.Service.Partition

theorem cut_price {d n l : ℕ} (hn : 1 < n)
    (hl : l ≤ levelBudget d n * Nat.clog 2 n) :
    (l+1)^2 ≤ n * (cutMonomial.eval (d+2) (logSize n+1))^2 := by
  let L := logSize n+1
  have hx : Nat.clog 2 n+1 ≤ L := Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.le_add_right n 2))
  have hs : 0 < Nat.sqrt n := Nat.le_sqrt.mpr hn.le
  have hp : 0 < L := by omega
  have hb : l ≤ 2*(Nat.sqrt n*((d+2)^4*L^3)) := by
    refine hl.trans ?_
    unfold levelBudget RightAction.Primitive.normBudget
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left ((d+2)^2) hx) 2)))
      ((Nat.le_succ _).trans hx)).trans ?_
    exact le_of_eq (by ring)
  have h₁ : l+1 ≤ Nat.sqrt n * ((d+2)^6*L^3) := by
    have hpos : 0 < Nat.sqrt n*((d+2)^4*L^3) := by positivity
    have hpow := Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 2
    calc
      _ ≤ 2^2*(Nat.sqrt n*((d+2)^4*L^3)) := by omega
      _ ≤ (d+2)^2*(Nat.sqrt n*((d+2)^4*L^3)) := Nat.mul_le_mul_right _ hpow
      _ = _ := by ring
  refine (Nat.pow_le_pow_left h₁ 2).trans ?_
  rw [mul_pow,pow_two (Nat.sqrt n)]
  exact Nat.mul_le_mul_right _ (Nat.sqrt_le n)

variable {d : ℕ} {x : Faithful.Input d}

def Sharp (t : Terminal x cutMonomial) : Prop :=
  (t.frame.topLog+1)^2 ≤ x.degree * (cutMonomial.eval (d+2) (logSize x.degree+1))^2

theorem terminal_sharp (hd : 5 ≤ d) (hx : 1 < x.degree) :
    Sharp (terminal hd x hx) := by
  let t := terminal hd x hx
  change (Nat.clog 2 (Nat.card (t.extended ⧸ t.topMap.ker))+1)^2 ≤ _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange t.topMap).toEquiv,t.topMap_range,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivRange t.action.toPerm).toEquiv]
  let s := x.cover.generators
  have hs : listGroup s = ⊤ := x.cover.generated
  let P := x.domain.terminal s hs
  change (Nat.clog 2 (Nat.card (x.cover.group ⧸ P.numbered.toPerm.ker))+1)^2 ≤ _
  rw [P.numbered_kernel]
  apply cut_price hx
  simpa using x.domain.terminal_log s hs x.group_class

theorem Sharp.frame_scale {t : Terminal x cutMonomial} (h : Sharp t) (hs : 1 ≤ x.degree) :
    t.frame.scale^2 ≤ x.degree *
      ((cutMonomial.plus ⟨0,1⟩).eval (d+2) (logSize x.degree+1))^2 := by
  have hl : 2 ≤ logSize x.degree+1 := Nat.succ_le_succ (Nat.clog_pos (by decide) (by omega))
  have add := Monomial.plus_eval cutMonomial ⟨0,1⟩ (by omega : 0 < d+2) hl
  rw [show (Monomial.mk 0 1).eval (d+2) (logSize x.degree+1) =
      logSize x.degree+1 from by simp [Monomial.eval]] at add
  have hu : t.frame.scale ≤ t.frame.topLog+1+(t.frame.maxLog+1) := by
    unfold Ordinary.Frame.scale
    omega
  exact (Nat.pow_le_pow_left hu 2).trans
    ((Ordinary.Rules.square_sum h (t.frame_max hs)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left add 2)))

end GI.LogSquared
