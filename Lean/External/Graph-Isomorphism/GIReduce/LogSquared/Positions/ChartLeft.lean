module

public import GIReduce.LogSquared.Positions.ChartMarks

@[expose] public section

/-!
# Invert the computed transversal for right multiplication by the target stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η) (l : List S)
    (hl : listGroup l = ⊤)

variable {r : ℕ} (h : LinearLayout A w u r p) (v : (heavy D η fixedNames).Frame)
    (i : Option (Heavy A w u))

def leftList (r : ℕ) := (rowTails D η fixedNames hi l hl v i r).map (·⁻¹)

include h in
theorem left_cover {B : Finset (Light A w u)} (hc : B.card ≤ limit r (level u))
    (hm : ∀ g, η g ∈ batch D B) (hv : (heavy D η fixedNames).length v ≤ 4*r) :
    let L := testRow (heavy D η fixedNames) (light D η) v i
    let ts := leftList D η fixedNames hi l hl v i r
    ts.length ≤ rowCap u r ∧ ∀ g, ∃ t ∈ ts, ∃ a ∈ L, t * a = g := by
  have he := row_output D η fixedNames hi l hl h v i hc hm hv
  refine ⟨by rw [leftList,List.length_map]; exact he.2.1,fun g => ?_⟩
  obtain ⟨t,ht,ha⟩ := he.1.covers g⁻¹
  exact ⟨t⁻¹,List.mem_map_of_mem ht,_,Subgroup.inv_mem _ ha,by
    rw [mul_inv_rev,inv_inv,inv_inv,inv_mul_cancel_left]⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

