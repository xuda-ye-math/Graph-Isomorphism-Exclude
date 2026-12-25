module

public import GITheory.LogSquared.Positions.RankWeights
public import GITheory.LogSquared.Positions.AxisLift

@[expose] public section

/-!
# Counting commuting nonabelian subgroups by independent operators
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankAxes
variable {G I R D : Type} [Group G] [Ring R] [Field D] [Algebra D R]
    (φ : G →* R) (hφ : Injective φ) (L : I → Subgroup G)
    (hn : ∀ i, ¬ IsMulCommutative (L i))
    (hc : ∀ i j, i ≠ j → L i ≤ centralizer (L j : Set G))

def bracket (D : Type) [Field D] [Algebra D R] (a : G) : Module.End D R where
  toFun x := φ a * x - x * φ a
  map_add' _ _ := by rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' b x := by
    change _ = b • _
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]

include hφ hn hc in
theorem independent : ∃ g : I → G, LinearIndependent D (fun i => φ (g i)) := by
  have hp (i : I) : ∃ a b : L i, a * b ≠ b * a := by
    by_contra! h
    exact hn i (isMulCommutative_iff.mpr h)
  choose a b h using hp
  refine ⟨fun i => (b i).val, linearIndependent_iff'.mpr ?_⟩
  intro s f he i hi
  let u := bracket φ D (a i).val
  have hz (j : I) (hj : j ≠ i) : u (φ (b j).val) = 0 := by
    apply sub_eq_zero.mpr
    rw [← map_mul,← map_mul]
    exact congrArg φ (mem_centralizer_iff.mp (hc j i hj (b j).property) _ (a i).property)
  have hx : u (φ (b i).val) ≠ 0 := by
    intro h0
    apply h i
    apply Subtype.ext
    apply hφ
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
    exact sub_eq_zero.mp h0
  have hu := congrArg u he
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at hu
  · rw [map_smul] at hu
    exact (smul_eq_zero.mp hu).resolve_right hx
  intro j _ hj
  rw [map_smul,hz j hj,smul_zero]

end RankAxes

end GI.LogSquared.Positions
end

