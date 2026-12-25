module

public import Isomorphism.LogSquared.CoreRAM.Route
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Bounds
public import GIReduce.Bound.LogSquared.VectorEntry.Probe
public import GIReduce.Bound.LogSquared.CoreSearch.Install

@[expose] public section

/-!
# Word length at the reached vector addresses

The degree, number of action rows and the two permutation widths
come from different invariants. Only the roots and cover generators
require the twelfth power of the vector bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.RAM GI.RAM.Formula GI.RAM.First
open GI.Quartic.Large.Linear.Jobs
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.LogSquared.Wide
open Wide.Track

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

def query (j : Internal d) (A : Relative N u w v) (x y : N.V) : Transport.Query :=
  ⟨d,p,P,N,u,w,v,A,j.measure,x,y⟩

theorem fits (main : GI.CFSG) (A : Relative N u w v)
    (hn : N.Bounds (VectorEntry.size j e)) (hr : A.roots.length ≤ (VectorEntry.size j e)^12)
    (path : Track.Reaches R e A.profile) (x y : N.V) :
    Transport.Fits (query j A x y) ((VectorEntry.size j e)^12) := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have C := (full_cost main path).trans (Track.Child.power_bound e d j.measure h)
  have he : A.profile.cost (weight d e) ≤ Cost.extent j e :=
    C.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (by unfold Track.Child.sizePower; omega))
  have grow : Cost.extent j e ≤ (VectorEntry.size j e)^12 :=
    (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      ((Nat.le_self_pow (by decide : 39 ≠ 0) _).trans (Nat.le_self_pow (by decide : 12 ≠ 0) _))
  have six := Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hn.large) (by decide : 6 ≤ 12)
  have mass : u ≤ A.profile.mass := Mixed.Vector.bits_large (Fact.out : p.Prime).one_lt u
  have width : w ≤ A.profile.volume := Nat.le_mul_of_pos_right _ (A.positive.trans_le mass)
  have top := (A.profile.domain_le (weight d e)).trans ((A.profile.weight_le _).trans he)
  have mu := (Cost.room j e).trans grow
  exact ⟨(by decide : 5 ≤ 16).trans (j.min_measure.trans mu),mu,
    hn.characteristic.trans ((Cost.extent_degree j e).trans grow),hn.degree.trans six,
    (VectorEntry.dimension main A path).trans (Nat.le_self_pow (by decide : 12 ≠ 0) _),
    width.trans ((A.profile.volume_le _).trans (he.trans grow)),top.trans grow,
    hn.points.trans six,(le_max_left _ _).trans (hn.width.trans six),
    (le_max_right _ _).trans (hn.width.trans six),hn.gens,hr⟩

end GI.LogSquared.CoreRAM
end
