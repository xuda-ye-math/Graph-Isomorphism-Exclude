module

public import GIReduce.Bound.LogSquared.TerminalEntry.Survey

@[expose] public section

/-!
# All grid inputs fit one fixed ambient size
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open Terminal Track.Cost

def tablePower (e : ℕ) := Child.sizePower e * 10 * 39 * (4 * (12 * 14))

theorem size_degree (j : Internal d) (e : ℕ) : d ≤ VectorEntry.size j e :=
  (extent_degree j e).trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
    (Nat.le_self_pow (by decide : 39 ≠ 0) _))

set_option exponentiation.threshold 1024 in
theorem table_bound (hl : tablePower e ≤ l) :
    Principal.size.eval (Scales.mk d).P (VectorEntry.size j e) ≤ Origin.size j l l := by
  rw [Principal.size,Monomial.eval,pow_zero,one_mul,VectorEntry.size,extent,
    ← pow_mul _ _ 10,← pow_mul _ _ 39,← pow_mul _ _ (4*(12*14)),Origin.size,← mul_pow]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (hl.trans (Nat.le_add_right _ _))

theorem adequate (hl : tablePower e ≤ l) : required e ≤ l := by
  unfold required
  unfold tablePower at hl
  apply le_trans _ hl
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by decide)

end GI.LogSquared.Wide.TerminalEntry
end
