module

public import GIReduce.Bound.LogSquared.Affine.Roster
public import GIReduce.Bound.LogSquared.Affine.Return

@[expose] public section

/-!
# Preparing a single short affine matrix

The denominator membership test supplies equality on the orbit.
No equality oracle for an abstract quotient is an input.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.Tables.Fixed
namespace Marker
variable [DecidableEq P] {i : w.Index} (z : Marker w i)

def rows [DecidableEq (N.G ⧸ w.B)] : Rows w (z.roster).points.length where
  action := (z.roster).action
  tag := z.tag
  inside j := by
    have ht := (inferInstance : w.U.Normal).conj_mem _
      (w.upper_le i z.lift.property) (z.rep j)⁻¹
    rw [inv_inv] at ht
    exact ht
  visible := by
    have h : z.element.val ∈ (z.roster).points := by
      obtain ⟨t,ht,he⟩ := z.reached_all 1
      exact List.mem_map.mpr ⟨t,ht,he.trans ((moves w).act_one _)⟩
    obtain ⟨j,hj⟩ := List.get_of_mem h
    exact ⟨j,fun hq => z.nontrivial (Subtype.ext (hj.symm.trans
      ((z.value j).symm.trans hq)))⟩
  move j g := by
    rw [z.value,(z.roster).equivariant,map_mul,map_mul,map_inv,z.value]
    rfl

end Marker

variable [DecidableEq P] (w : x.Seed) (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

structure Ready (w : x.Seed) where
  count : ℕ
  rows : Rows w count
  bound : count ≤ N.dimension * d ^ ShortClass.degreePower

def prepare (main : CFSG) : Ready w :=
  letI : DecidablePred (· ∈ w.B) := fun g =>
    decidable_of_iff (N.domain.member w.lower.gens g = true)
      ((N.domain.member_iff _ _).trans (by rw [w.lower.generated]))
  let z := select w (w.label 1) main
  ⟨_,z.rows,z.length.trans (Nat.mul_le_mul_right _ (w.row_bound hs hn))⟩

end GI.LogSquared.Affine
