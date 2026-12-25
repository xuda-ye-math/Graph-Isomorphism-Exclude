module

public import GIReduce.Bound.LogSquared.Focused.EarlySize

@[expose] public section

/-!
# The early comparison from split tables

Use the inverse of the prescribed multiplier in the binary test.
The input to the comparison is a coset from the current trace. The
bounds do not require this coset to be a correct reply.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Early
open Track
variable {e work calls : ℕ} (main : GI.CFSG) (y : Track.Ticket F e)

structure Space (F : Frame j) (c : Rules) (w u N e : ℕ) : Prop where
  reserve : Reserve F e c u
  width : Wide.width d w + 1 ≤ N
  packets : degree j e ^ 42 ≤ N
  square : (Labels.allowance d N)^2 ≤ N
  bits : (2*N)^42 ≤ c.prices.bits.eval (scale d) j.measure
  cap : Gate.Cap j (2*N) u
  base : 4*letters F+1+Labels.allowance d N ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)

variable (U : Space F c w u N e) (P : TablesAt F c w u N work calls) (fee : ℕ)

include U main in
theorem capacity (x : y.frame.RowSource) :
    Capacity F c w u N (letters F) x.Q where
  width := U.width
  square := U.square
  bits := U.bits
  cap := U.cap
  base := U.base
  top := x.top_order.trans ((ambient main y).trans (Nat.mul_le_mul_left _ U.reserve.ambient))
  index h := by
    have hh := top main y
    rw [h,Nat.zero_add] at hh
    exact x.top_order.trans (hh.trans
      (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) U.reserve.index))

def first :
    Track.First y.frame y.exact F c w u
      (fee + Route.effort (degree j e) (degree j e) fee work)
      (Route.count (degree j e) (degree j e) calls) := by
  intro z
  let s := y.frame.earlyStage y.exact
  let A := Rows.left s z
  let D := Rows.right s z
  letI := (A.pair_injective D).decidableEq
  let V := capacity main y U (s.source z)
  let x := Rows.diagonal s z
  let m := Rows.shift s z
  have hg := (A.pairNumbered D).classBound
  have hw := length main y z
  have hr := rows main y z
  have ht := A.passes D
  exact {
    body := Diagonal.run P V U.packets x hw hg hr ht 1 m⁻¹ fee
    valid f h := (Diagonal.correct P V U.packets x hw hg hr ht 1 m⁻¹ fee f h).trans
      (A.equalizer D m)
    work f := (Diagonal.price P V U.packets x hw hg hr ht 1 m⁻¹ fee f).1
    calls f := (Diagonal.price P V U.packets x hw hg hr ht 1 m⁻¹ fee f).2 }

end Early
end GI.LogSquared.Wide.Focused
end
