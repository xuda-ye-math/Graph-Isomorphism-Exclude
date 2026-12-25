module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Cyclic
public import GIReduce.Bound.LogSquared.Synchronized.Install

@[expose] public section

/-!
# The final top uses a single reserved increment for the cyclic index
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
variable (main : GI.CFSG) (path : Track.Reaches R e A.profile)
include main path

theorem index_bound :
    S.terminal.top.logIndex ≤ R.topLog + CurrentTop.parameter d j.measure ^ Raised.index (power e) := by
  have hb : u+1 ≤ (power e).eval (Scales.mk d).P j.measure := by
    have h₀ : u ≤ Track.weight d e * A.profile.mass :=
      (Mixed.Vector.bits_large (Fact.out : p.Prime).one_lt u).trans
        (Nat.le_mul_of_pos_left _ (Track.width_pos d e))
    have hw : u+1 ≤ A.profile.weight (Track.weight d e) := by unfold Mixed.State.weight; omega
    exact hw.trans ((A.profile.weight_le _).trans ((Track.full_cost main path).trans
      ((power e).monotone (Scales.mk d).degree_le_P le_rfl)))
  exact S.index.trans_le ((Mixed.Vector.cyclic_index A.top C.D).trans
    ((Nat.add_le_add_left (C.index.trans (CurrentTop.allowance_bound hb)) _).trans
      (Track.order main path)))

theorem ambient :
    Nat.clog 2 (Nat.card S.terminal.top.cover.denote) ≤
      R.scale * (Raised.increase (Raised.index (power e))).eval (d+2)
        (Nat.clog 2 j.measure+1) := by
  rw [S.order]
  let r := Raised.index (power e)
  have hp : CurrentTop.parameter d j.measure ≤ (d+2)*(Nat.clog 2 j.measure+1) := by
    rw [CurrentTop.parameter,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  apply le_trans _ (Nat.mul_le_mul_left _
    (Monomial.plus_eval ⟨0,0⟩ ⟨r,r⟩ (by omega : 0 < d+2) (Frame.log_pos j)))
  rw [Nat.mul_add,Monomial.eval,Monomial.eval,pow_zero,pow_zero,one_mul,mul_one,← mul_pow]
  have ht : Nat.clog 2 (Nat.card A.Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ r :=
    Selected.order main path
  have hl : Nat.clog 2 (Nat.card A.top.ker) ≤ R.maxLog := path.localOrder
  apply (Mixed.Vector.top_order A.top (K := A.top.ker) le_rfl).trans
  have hs := (Nat.pow_le_pow_left hp r).trans (Nat.le_mul_of_pos_left _
    (show 0 < R.scale from Nat.succ_pos _))
  change _ ≤ R.scale + R.scale * ((d+2)*(Nat.clog 2 j.measure+1))^r
  unfold Frame.scale at *
  omega

end GI.LogSquared.Wide.TerminalEntry
end
