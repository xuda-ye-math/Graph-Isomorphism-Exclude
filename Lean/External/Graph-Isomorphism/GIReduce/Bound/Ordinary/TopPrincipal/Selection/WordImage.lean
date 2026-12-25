module

public import GIReduce.Position.Batches.Transversal
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Local group images computed from a word test

The representative computation only uses the generators and a
Boolean kernel test. No equality operation on the codomain is
needed. The induced quotient is canonically the desired image.
-/

namespace GI.Vector.Coordinates.WordImage

open GI.Position.Batches

variable {G L : Type} [Group G] [Group L] (f : G →* L)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ f.ker) (s : List G) (cap : ℕ)

def representatives : List G := tails f.ker test ok s cap

def roster : List (G ⧸ f.ker) := (representatives f test ok s cap).map (QuotientGroup.mk' f.ker)

def dec : DecidableEq (G ⧸ f.ker) := cosetEq f.ker test ok

theorem image_read (g : G) :
    QuotientGroup.quotientKerEquivRange f (QuotientGroup.mk' f.ker g) = f.rangeRestrict g := rfl

variable [Finite G] (hs : listGroup s = ⊤) (hi : Nat.card f.range ≤ cap)

include hs hi in
theorem spec :
    (representatives f test ok s cap).length ≤ cap ∧
    ∀ g, ∃ r ∈ representatives f test ok s cap, f r = f g := by
  obtain ⟨hl,hc⟩ := tails_spec f.ker test ok s cap hs (by rwa [Subgroup.index_ker])
  refine ⟨hl,fun g => ?_⟩
  obtain ⟨r,hr,he⟩ := hc g
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at he
  exact ⟨r,hr,he.symm⟩

include hs hi in
theorem full (x : G ⧸ f.ker) : x ∈ roster f test ok s cap := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective f.ker x
  obtain ⟨r,hr,he⟩ := (spec f test ok s cap hs hi).2 g
  refine List.mem_map.mpr ⟨r,hr,(QuotientGroup.quotientKerEquivRange f).injective ?_⟩
  rw [image_read,image_read]
  exact Subtype.ext he

include hs hi in
theorem length : (roster f test ok s cap).length ≤ cap := by
  rw [roster,List.length_map]
  exact (spec f test ok s cap hs hi).1

end GI.Vector.Coordinates.WordImage
