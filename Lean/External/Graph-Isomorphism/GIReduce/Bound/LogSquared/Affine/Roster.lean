module

public import GIReduce.Bound.LogSquared.Affine.Orbit
public import GIReduce.Bound.LogSquared.Affine.Rows

@[expose] public section

/-!
# Enumerating only the marked conjugates

The search compares points by membership in the supplied denominator.
The full quotient is never enumerated. The list of group words is kept
in the order of the reached markers, so lifting a row is a lookup.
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

open GI.Sift
variable [DecidableEq (N.G ⧸ w.B)]

def reps := stages (moves w) z.element.val N.gens (w.points.length * d^ShortClass.degreePower)

theorem reached_all (g : N.G) : ∃ r ∈ z.reps, z.image r = z.image g := by
  have h := z.size
  rw [← Nat.card_coe_set_eq] at h
  exact (mem_reached _ _ _).mp (reached_complete (moves w) z.element.val N.gens
    (Subtype.val : Set.range z.image → _) (fun b _ => ⟨⟨_,b,rfl⟩,rfl⟩) _ h
    (show g ∈ listGroup N.gens from N.generated.symm ▸ mem_top _))

def roster : Tables.Roster (moves w) where
  points := z.reps.map z.image
  distinct := stages_nodup _ _ _ _
  closed := by
    intro y hy g
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨t,ht,he⟩ := z.reached_all (r*g)
    exact List.mem_map.mpr ⟨t,ht,he.trans ((moves w).act_mul _ _ _)⟩

theorem length : (z.roster).points.length ≤ w.points.length * d^ShortClass.degreePower := by
  change (z.reps.map _).length ≤ _
  rw [List.length_map,reps,← reached_card]
  have h := z.size
  rw [← Nat.card_coe_set_eq] at h
  exact (reached_bound _ _ _ (Subtype.val : Set.range z.image → _)
    (fun b _ => ⟨⟨_,b,rfl⟩,rfl⟩) _).trans h

def rep (j : (z.roster).Index) :=
  z.reps.get ⟨j.val,by simpa only [roster,List.length_map] using j.isLt⟩

def tag (j : (z.roster).Index) :=
  (z.rep j)⁻¹ * z.lift.val * z.rep j

theorem value (j : (z.roster).Index) :
    w.q (z.tag j) = (z.roster).atRow j := by
  change _ = (z.reps.map z.image)[j.val]'(show j.val < (z.reps.map z.image).length from j.isLt)
  rw [List.getElem_map,tag,map_mul,map_mul,map_inv]
  rfl

end Marker
end GI.LogSquared.Affine
