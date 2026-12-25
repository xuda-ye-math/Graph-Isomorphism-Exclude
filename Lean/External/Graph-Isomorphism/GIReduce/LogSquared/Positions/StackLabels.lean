module

public import GIReduce.LogSquared.Positions.StackEmpty
public import Mathlib.Algebra.Group.Submonoid.Finite

@[expose] public section

/-!
# Generating the independent matrix product without listing its elements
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

abbrev component (i : Heavy A w u) := (D.chart (A.color i.val)).G

def productGenerators : List (HeavyProduct D) :=
  (heavyOrder D).flatMap fun i : Heavy A w u =>
    (D.chart (A.color i.val)).elements.rows.map (Pi.mulSingle (M := component D) i)

theorem product_top : listGroup (productGenerators D) = ⊤ := by
  apply top_unique
  intro g _
  apply Submonoid.pi_mem_of_mulSingle_mem (f := component D) g
  intro i
  apply Subgroup.subset_closure
  exact List.mem_flatMap.mpr ⟨i,suborder_full D _ i,
    List.mem_map.mpr ⟨g i,(D.chart _).elements.all _,rfl⟩⟩

include h in
theorem product_length : (productGenerators D).length ≤ u * 2^(r^2) := by
  rw [productGenerators,List.length_flatMap]
  have he (i : Heavy A w u) :
      ((D.chart (A.color i.val)).elements.rows.map
        (Pi.mulSingle (M := component D) i)).length ≤ 2^(r^2) := by
    rw [List.length_map]
    exact (D.chart _).sizes.1.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded i.val) _))
  refine (List.sum_le_length_nsmul _ (2^(r^2)) ?_).trans ?_
  · intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    exact he i
  rw [List.length_map,heavyOrder,suborder_length,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans h.slots)

abbrev assignment := (heavyCore D).subtype.comp (coordinates D).symm.toMonoidHom

theorem assignment_fixed (g : HeavyProduct D) (x : Heavy A w u) :
    (assignment D g).val.outer x.val = x.val :=
  (core_iff D _).mp ((coordinates D).symm g).property |>.1 _

def productNamed := heavy D (assignment D) (assignment_fixed D)

theorem product_width (x : Heavy A w u) :
    (productNamed D).width x = w (A.color x.val) :=
  heavy_width D (assignment D) (assignment_fixed D) x

theorem product_mass :
    ∑ x, (productNamed D).width x ≤ LinearLayout.mass A w := by
  simp only [product_width]
  exact Finset.sum_le_sum_of_injOn (fun x : Heavy A w u => x.val)
    Subtype.val_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => Nat.zero_le _)

end Chart

end Mixed
end GI.LogSquared.Positions
end

