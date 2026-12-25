module

public import GIReduce.Bound.LogSquared.Affine.Prepare
public import GIReduce.Vector.Affine.Principal.SlotCost

@[expose] public section

/-!
# A compact action for perfect projective layers

Apply the same orbit search to the adjoint frame. The adjoint
module need not be simple and its job is principal. Neither
condition enters the marker search or the kernel calculation.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.Tables.Fixed
namespace Marker
variable [DecidableEq P] {i : w.Index} (z : Affine.Marker w i)

variable [DecidableEq (N.G ⧸ w.B)]

theorem exact (g : N.G) : g ∈ z.rows.action.toPerm.ker ↔
    ∀ t ∈ w.U, w.q t * w.q g = w.q g * w.q t := by
  constructor
  · intro h t ht
    exact mem_centralizer_iff.mp (z.rows.centralizes g h) _ (mem_map_of_mem w.q ht)
  intro hc
  apply (z.rows.action.ker_iff_fixed _).mpr
  intro j
  apply z.roster.injective
  rw [← z.value,← z.value]
  have h := z.rows.move j g
  rw [map_mul,map_mul,map_inv,mul_assoc,hc _ (z.rows.inside j),inv_mul_cancel_left] at h
  exact h

end Marker

variable [DecidableEq P] {K : N.NormalNode} (u : N.PerfectLayer K)

def perfect (main : CFSG) :
    {q : N.LayerMap u.U // q.size ≤ u.w.points.length * d^ShortClass.degreePower} := by
  letI : DecidablePred (· ∈ u.w.B) := fun g =>
    decidable_of_iff (N.adjointFrame.domain.member u.w.lower.gens g = true)
      ((N.adjointFrame.domain.member_iff _ _).trans (by rw [u.w.lower.generated]))
  let z := Affine.select u.w (u.w.label 1) main
  refine ⟨⟨_,z.rows.action.toPerm,?_⟩,z.length⟩
  ext g
  exact (Marker.exact z g).trans (u.quotient_central g).symm

end GI.LogSquared.Central
