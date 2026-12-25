module

public import GITheory.Group.Height.Outer.Suzuki.Inner
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# The outer group of a simple Suzuki group is abelian

A commutator of the ordered pair stabilizer fixes the torus. If the
twist is nontrivial, this already makes the commutator inner. For
the identity twist the torus is trivial and all the pair actions
on translations commute.
-/

namespace GI.Suzuki

open GI.Height.OuterBudget.Opposite GI.Simple
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

include hπ in
theorem unit_of_fixed (h : ∀ x, π x = x) (c : Fˣ) : c = 1 := by
  have he := hπ c.val
  rw [h,h,sq] at he
  apply Units.ext
  apply mul_left_cancel₀ c.ne_zero
  rw [Units.val_one,mul_one,← he]

theorem pair_of_fixed [IsSimpleGroup (group π)] (h : ∀ x, π x = x) :
    Subgroup.derivedSeries (A hπ) 1 = ⊥ := by
  apply (commutator_eq_bot_iff _).mpr
  apply isMulCommutative_iff.mpr
  intro a b
  have he (f : A hπ) (c : Fˣ) : f.val (diagonal π c) = diagonal π c := by
    rw [unit_of_fixed hπ h c,diagonal_one,map_one]
  obtain ⟨_,_,ha⟩ := weights hπ a (he a)
  obtain ⟨_,_,hb⟩ := weights hπ b (he b)
  exact weights_commute hπ ha hb

include hπ in
theorem outer_derived [Finite F] [IsSimpleGroup (group π)] :
    Subgroup.derivedSeries (Outer (group π)) 1 = ⊥ := by
  by_cases ht : ∀ x, π x = x
  · exact derived (normalize_pair hπ) (pair_of_fixed hπ ht)
  obtain ⟨x,hx⟩ := not_forall.mp ht
  rw [← Subgroup.map_derivedSeries_eq (project_onto (normalize_pair hπ)),Subgroup.map_eq_bot_iff]
  intro a ha
  obtain ⟨l,d,hw⟩ := weights hπ a (fixes_diagonal hπ a ha)
  exact (QuotientGroup.eq_one_iff (N := inner (group π)) _).mpr (hw.inner hπ hx)

end GI.Suzuki

namespace GI.Simple

universe v
variable {T : Type*} [Group T] [IsSimpleGroup T]

theorem SuzukiFamily.outer_derived (h : SuzukiFamily.{_,v} T) :
    Subgroup.derivedSeries (Outer T) 1 = ⊥ := by
  obtain ⟨F,_,_,π,hπ,⟨e⟩⟩ := h
  have := e.isSimpleGroup
  rw [← Subgroup.map_derivedSeries_eq (f := (outerCongr e).toMonoidHom) (outerCongr e).surjective,
    Suzuki.outer_derived hπ,Subgroup.map_bot]

theorem SuzukiFamily.outer_abelian (h : SuzukiFamily.{_,v} T) : IsMulCommutative (Outer T) :=
  (commutator_eq_bot_iff _).mp h.outer_derived

theorem SuzukiFamily.outer_solvable (h : SuzukiFamily.{_,v} T) : Group.IsSolvable (Outer T) :=
  (Group.isSolvable_def _).mpr ⟨1,h.outer_derived⟩

end GI.Simple
