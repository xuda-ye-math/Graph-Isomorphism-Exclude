module

public import GITheory.Group.Height.Outer.PSL.Quotient

@[expose] public section

/-!
# The outer group is metabelian

In each of the four possible orientations, the two products in opposite
orders carry the same field automorphism and the same graph factor.
Their quotient therefore belongs to the abelian image of the diagonal
kernel. This argument also covers fields of order two and three.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

open GI.Simple
open scoped MatrixGroups commutatorElement

variable {n : ℕ} {F : Type*} [Field F] [Finite F]

def scalarImage (n : ℕ) (F : Type*) [Field F] [Finite F] : Subgroup (Outer PSL(n+3,F)) :=
  (fieldMap n F).ker.map (project n F)

theorem scalarImage_commute {x y : Outer PSL(n+3,F)}
    (hx : x ∈ scalarImage n F) (hy : y ∈ scalarImage n F) : x * y = y * x := by
  obtain ⟨e,he,rfl⟩ := hx
  obtain ⟨f,hf,rfl⟩ := hy
  rw [← map_mul,← map_mul,kernel_commute he hf]

theorem compare_products {x y : Outer PSL(n+3,F)} (e f : stabilizer n F)
    (t : Outer PSL(n+3,F)) (hx : x*y = project n F e * t) (hy : y*x = project n F f * t)
    (h : fieldMap n F e = fieldMap n F f) : ⁅x,y⁆ ∈ scalarImage n F := by
  refine ⟨e*f⁻¹,?_,?_⟩
  · change fieldMap n F (e*f⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  rw [commutatorElement_def,mul_assoc,← mul_inv_rev,hx,hy,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel_right,map_mul,map_inv]

theorem outer_commutator (x y : Outer PSL(n+3,F)) : ⁅x,y⁆ ∈ scalarImage n F := by
  obtain ⟨e,rfl|rfl⟩ := outer_cases x <;> obtain ⟨f,rfl|rfl⟩ := outer_cases y
  · apply compare_products (e*f) (f*e) 1
    · rw [map_mul,mul_one]
    · rw [map_mul,mul_one]
    rw [map_mul,map_mul,RankTwo.field_commute]
  · apply compare_products (e*f) (f*reverseRoots e) (twist n F)
    · rw [map_mul,mul_assoc]
    · rw [map_mul,mul_assoc,twist_swap,mul_assoc]
    rw [map_mul,map_mul,field_reverse,RankTwo.field_commute]
  · apply compare_products (e*reverseRoots f) (f*e) (twist n F)
    · rw [map_mul,mul_assoc,twist_swap,mul_assoc]
    · rw [map_mul,mul_assoc]
    rw [map_mul,map_mul,field_reverse,RankTwo.field_commute]
  apply compare_products (e*reverseRoots f) (f*reverseRoots e) 1
  · rw [map_mul,← mul_assoc,mul_assoc _ (twist n F),twist_swap,
      mul_assoc,mul_assoc,twist_sq,mul_one,mul_one]
  · rw [map_mul,← mul_assoc,mul_assoc _ (twist n F),twist_swap,
      mul_assoc,mul_assoc,twist_sq,mul_one,mul_one]
  rw [map_mul,map_mul,field_reverse,field_reverse,RankTwo.field_commute]

theorem outer_derived (n : ℕ) (F : Type*) [Field F] [Finite F] :
    Subgroup.derivedSeries (Outer PSL(n+3,F)) 2 = ⊥ := by
  have h : Subgroup.derivedSeries (Outer PSL(n+3,F)) 1 ≤ scalarImage n F := by
    rw [Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_le.mpr fun x _ y _ => outer_commutator x y
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  exact Subgroup.mem_centralizer_iff.mpr fun _ hy => scalarImage_commute (h hy) (h hx)

end GI.Height.OuterBudget.Projective
