module

public import GIReduce.Bound.LogSquared.TerminalEntry.Room

@[expose] public section

/-!
# Providing the terminal channel at the original frame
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
def required (e : ℕ) := Track.Child.sizePower e * 10 * 39 * 6 * 2

variable (main : GI.CFSG) (path : Track.Reaches R e A.profile)
    (hn : N.Bounds (VectorEntry.size j e)) (hl : required e ≤ l)
    (W Q : Monomial) (hw : Early.required e ≤ l) (hu : Early.sources e l ≤ t)

omit [DecidableEq P] in
include hn hl in
theorem cover_size : (Fintype.card P)^2 ≤ Origin.size j l l := by
  apply (Nat.pow_le_pow_left hn.degree 2).trans
  rw [VectorEntry.size,Cost.extent,← pow_mul _ _ 10,← pow_mul _ _ 39,← pow_mul _ _ 6,← pow_mul _ _ 2,Origin.size,← mul_pow]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (hl.trans (Nat.le_add_right _ _))

variable {H B : Type} [Group H] [Group B] (Z : LocalBase d)
    (i : H →* N.G) (ρ : H →* Z.group) {ν : H →* B}
    (hk : ν.ker = (A.denote.comp i).ker ⊓ ρ.ker)
    (hz : Z.degree ≤ Labels.allowance d (Origin.size j l l))

include main path hn hl hw hu hz in
theorem channel_room :
    Room R (Early.rules e l W Q) l (base S.terminal Z i ρ hk l)
      (2 * Origin.size j l l) (width d l) := by
  refine fits S.terminal Z i ρ hk (Early.ready R W Q hw hu)
    (j.min_measure.trans (Origin.lower l l j).1) (cover_size hn hl) hz
    (ambient S main path) ?_
  intro h
  have hi := index_bound S main path
  rw [h,Nat.zero_add] at hi
  exact hi

end GI.LogSquared.Wide.TerminalEntry
end
