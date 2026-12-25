module

public import GIReduce.Bound.LogSquared.Affine.Rows

@[expose] public section

/-!
# Detecting an offset by simultaneous linear comparisons

The same group element must act in every comparison. Equivariance
of the tags shifts the right hand side by the actual row permutation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

namespace Rows
variable (R : Rows w m)

def source (i : Fin m) := x.f (R.tag i)

def target (i : Fin m) :=
  N.action.act (R.tag i) x.target + x.f (R.tag i) - x.target

theorem detects (hs : N.action.Simple) (v : N.V)
    (hv : ∀ i, N.action.act (R.tag i) v = v) : v = 0 := by
  apply noFixed hs w.active
  exact R.lift_le (N.action.vectors.stabilizer v) (fun g hg => w.silent.1 g hg v) hv

theorem change_tag (g : N.G) (i : Fin m) :
    N.action.act g (R.source i) + x.f g =
    N.action.act (R.tag (R.action.act i g)) (x.f g) + x.f (R.tag (R.action.act i g)) := by
  have he : w.q (R.tag i * g) = w.q (g * R.tag (R.action.act i g)) := by
    rw [map_mul,map_mul,R.move,map_mul,map_mul,map_inv,← mul_assoc (w.q g),mul_inv_cancel_left]
  exact (x.cocycle _ _).symm.trans ((w.silent.congr x.cocycle he).2.trans (x.cocycle _ _))

theorem test (g : N.G) (i : Fin m) :
    N.action.act g (R.source i) = R.target (R.action.act i g) ↔
    N.action.act (R.tag (R.action.act i g)) (x.f g - x.target) = x.f g - x.target := by
  rw [target,map_sub,eq_sub_iff_add_eq,sub_eq_sub_iff_add_eq_add]
  rw [← add_left_inj (x.f g),add_right_comm,R.change_tag,add_right_comm,
    add_right_comm _ _ (x.f g),add_left_inj,add_comm (x.f g)]

theorem all_iff (hs : N.action.Simple) (g : N.G) :
    (∀ i, N.action.act g (R.source i) = R.target (R.action.act i g)) ↔ g ∈ x.solutions := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply R.detects hs
    intro j
    simpa only [RightAction.inv_act] using (R.test g _).mp (h (R.action.act j g⁻¹))
  · intro hg i
    apply (R.test g i).mpr
    rw [show x.f g = x.target from hg,sub_self,map_zero]

end Rows
end GI.LogSquared.Affine
