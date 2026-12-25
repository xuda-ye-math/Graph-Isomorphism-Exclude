module

public import GIReduce.Bound.LogSquared.Chief.Orbit
public import GITheory.FPT.Estimates

@[expose] public section

/-!
# Supplying the small-action construction under classification

Above the table threshold, the alternating recognition algorithm
recovers the natural letters. Below it, use the computed tag orbit.
The resulting degree exponent is uniform over all finite inputs.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Simple GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {J : TopBase d} {L H : Slice J} (w : PerfectStep L H) (v : w.context.Seed)

variable (main : CFSG) (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)

def identify (he : J.cyclicLifts = []) :
    {R : w.Action a // R.n ≤ J.logIndex * d ^ (ShortClass.degreePower+1)} :=
  if h : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0 then
    ⟨smallAction w v h,(small_degree w v main h he).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))⟩
  else
    let y := w.presentation v hd bound (Nat.lt_of_not_ge h)
    let r := y.search
    letI := v.equality
    let z := y.sample r.hit
    have hn := (by decide : 7 ≤ 9).trans z.size.1
    ⟨w.letters v a hd hn z.recognize, Nat.mul_le_mul (w.count_le v.split he)
      ((w.letter_bound v hd hn z.recognize).trans
        (Nat.le_self_pow (Nat.succ_ne_zero ShortClass.degreePower) d))⟩

theorem log_domain (d N : ℕ) : d+2+Nat.clog 2 N ≤ domain d N := by
  have h := Nat.clog_mono_right 2 (Nat.le_add_right N 2)
  rw [LogSquaredBudget.domain,Nat.mul_succ]
  have := Nat.le_mul_of_pos_left (Nat.clog 2 (N+2)) (by omega : 0 < d+2)
  omega

def build (j : ℕ) : SmallAction d j (j+ShortClass.degreePower) a where
  build {N} {x} h he {L H} u :=
    let R := identify u u.context.seed main hd bound he
    ⟨R.val,by
      refine R.property.trans ?_
      rw [Listed.limit,Nat.add_assoc j,pow_add _ j]
      exact Nat.mul_le_mul (h.2.trans (Nat.pow_le_pow_left (log_domain d N) _))
        (Nat.pow_le_pow_left ((Nat.le_add_right d 2).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _)⟩

noncomputable def tablePower := max 17408 ((2 * CFSG.rootExponent) ^ 2)

noncomputable def classified (j : ℕ) :
    SmallAction d j (j+ShortClass.degreePower) tablePower :=
  build main hd main.aut.order j

end GI.LogSquared.Chief
