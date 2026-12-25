module

public import GITheory.LogSquared.Positions.MoveAlgebraic

@[expose] public section

/-!
# Scalar extension of subspaces of the common finite form
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

variable {ι : Type} (b : Basis ι E V) (L : IntermediateField K E)
    (U : Submodule L (form b L))

def up := Submodule.span E ((form b L).subtype '' (U : Set (form b L)))

theorem inside (x : form b L) (hx : x ∈ U) : x.val ∈ up b L U :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem full {W : Submodule E V} (hw : ∀ x : form b L, x.val ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw ⟨b i,
    Submodule.subset_span (Set.mem_range_self i)⟩)

variable [Fintype ι] [FiniteDimensional E V]

theorem up_le : finrank E (up b L U) ≤ finrank L U := by
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  have hfree (F X : Type) [Field F] [AddCommGroup X] [Module F X] : Free F X := inferInstance
  have : Free L U := hfree L U
  let d := finBasis L U
  let f := (form b L).subtype.comp U.subtype
  let v := fun i => f (d i)
  have hl : up b L U ≤ Submodule.span E (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change f ⟨x,hx⟩ ∈ _
    rw [← d.sum_repr (⟨x,hx⟩ : U),map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact (Submodule.finrank_mono hl).trans ((finrank_range_le_card (R := E) v).trans_eq
    (Fintype.card_fin _))

theorem up_dim : finrank E (up b L U) = finrank L U := by
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  obtain ⟨W,hW⟩ := exists_isCompl U
  have ht : up b L U ⊔ up b L W = ⊤ := by
    apply full b L
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ U ⊔ W from hW.sup_eq_top.symm ▸ Submodule.mem_top)
    exact Submodule.mem_sup.mpr ⟨_,inside b L U y hy,_,inside b L W z hz,rfl⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (up b L U) (up b L W)
  rw [ht,finrank_top] at hs
  have hv := Submodule.finrank_add_eq_of_isCompl hW
  rw [dimension b L] at hv
  have := up_le b L W
  have := up_le b L U
  omega

end Descent
end Movement

end GI.LogSquared.Positions
end

