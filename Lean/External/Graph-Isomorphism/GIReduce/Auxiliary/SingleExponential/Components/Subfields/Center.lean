module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Test
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Linear

@[expose] public section

/-!
# Algorithmic center closure and linearity predicate for demands

A demand is linear when every leaf kernel contains the full center of
its simple corner. In prime coordinates, the corner center is the common
kernel of commutators with basis elements, and the center closure of a
subalgebra is spanned by pairwise products of center basis rows and
subalgebra basis rows. Properness reduces to comparing the reduced rank
with the corner dimension.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- A demand is linear when every leaf kernel contains the full center of its corner. -/
def Demand.Linear (A : Demand P R x y d) : Prop :=
  ∀ z, Subalgebra.center F (Corner (A.c z)) ≤ A.rules.K z

end GI.Auxiliary.SingleExponential.Components

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Ideals Aggregate Module

section DemandLinear

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

theorem enlargeDemand_linear (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) :
    (enlargeDemand A hproper).Linear :=
  center_le_enlargeDemand A hproper

end DemandLinear

section CornerCenter

variable {p m : ℕ} [Fact p.Prime] {C : Type} [Ring C] [Algebra (ZMod p) C]
    (b : Basis (Fin m) (ZMod p) C)

/-- Commutator linear map `x ↦ b k * x - x * b k` against the `k`-th basis element. -/
def adMap (k : Fin m) : C →ₗ[ZMod p] C :=
  LinearMap.mulLeft (ZMod p) (b k) - LinearMap.mulRight (ZMod p) (b k)

theorem adMap_apply (k : Fin m) (x : C) : adMap b k x = b k * x - x * b k := rfl

theorem center_eq_iInf_ker :
    (Subalgebra.center (ZMod p) C).toSubmodule = ⨅ k : Fin m, LinearMap.ker (adMap b k) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff, Submodule.mem_iInf]
  constructor
  · intro hx k
    rw [LinearMap.mem_ker, adMap_apply, hx (b k), sub_self]
  · intro hx y
    rw [← b.sum_repr y, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : b k * x = x * b k := sub_eq_zero.mp (LinearMap.mem_ker.mp (hx k))
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hk]

/-- Pairwise products of canonical center rows and subalgebra rows span `centerClosure E`. -/
def closureRows (E : Subalgebra (ZMod p) C) : List C :=
  (Common.rows b (Subalgebra.center (ZMod p) C).toSubmodule ×ˢ
    Common.rows b E.toSubmodule).map fun z => z.1 * z.2

theorem closureRows_span (E : Subalgebra (ZMod p) C) :
    rowSpan (ZMod p) (closureRows b E) = (centerClosure E).toSubmodule := by
  rw [centerClosure_toSubmodule]
  apply le_antisymm
  · rw [rowSpan, Submodule.span_le]
    rintro x hx
    obtain ⟨⟨z, e⟩, hze, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hz, he⟩ := List.mem_product.mp hze
    have hz' : z ∈ (Subalgebra.center (ZMod p) C).toSubmodule := by
      rw [← Common.rows_span b (Subalgebra.center (ZMod p) C).toSubmodule]
      exact Submodule.subset_span hz
    have he' : e ∈ E.toSubmodule := by
      rw [← Common.rows_span b E.toSubmodule]
      exact Submodule.subset_span he
    exact Submodule.mul_mem_mul hz' he'
  · rw [Submodule.mul_le]
    intro z hz e he
    rw [← Common.rows_span b (Subalgebra.center (ZMod p) C).toSubmodule] at hz
    rw [← Common.rows_span b E.toSubmodule] at he
    refine Submodule.span_induction (p := fun u _ => u * e ∈ rowSpan (ZMod p) (closureRows b E))
      ?_ ?_ ?_ ?_ hz
    · intro u hu
      refine Submodule.span_induction (p := fun v _ => u * v ∈ rowSpan (ZMod p) (closureRows b E))
        ?_ ?_ ?_ ?_ he
      · intro v hv
        exact Submodule.subset_span (List.mem_map.mpr ⟨(u, v), List.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ hv₁ hv₂
        rw [mul_add]
        exact Submodule.add_mem _ hv₁ hv₂
      · intro a v _ hv
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ a hv
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [add_mul]
      exact Submodule.add_mem _ hu₁ hu₂
    · intro a u _ hu
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ a hu

theorem centerClosure_eq_top_iff_card (E : Subalgebra (ZMod p) C) :
    centerClosure E = ⊤ ↔ (standardBasis b (centerClosure E).toSubmodule).1 = m := by
  let _ : Module.Finite (ZMod p) C := Module.Finite.of_basis b
  have hfin : (standardBasis b (centerClosure E).toSubmodule).1 =
      finrank (ZMod p) (centerClosure E).toSubmodule :=
    ((finrank_eq_card_basis (standardBasis b (centerClosure E).toSubmodule).2).trans
      (Fintype.card_fin _)).symm
  have hm : finrank (ZMod p) C = m :=
    (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  rw [hfin, ← hm]
  constructor
  · intro h
    rw [h]
    exact finrank_top (ZMod p) C
  · intro h
    have hsub : (centerClosure E).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq h
    apply top_unique
    intro x _
    exact (Subalgebra.mem_toSubmodule (centerClosure E)).mp (hsub.symm ▸ Submodule.mem_top)

end CornerCenter

end GI.Auxiliary.SingleExponential.Components.Subfields
