module

public import GIReduce.LogSquared.Coordinates.SliceProbes

@[expose] public section

/-! # Pull the ordered echelon rows back through a faithful representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.FiniteAlgebra Module
namespace SlotFrame
variable {F V W : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (u : V →ₗ[F] W) (hu : Function.Injective u)
    (a : Coordinates F W) (l : List W) (hl : rowSpan F l = u.range)

abbrev reduced := echelon l a.tests

theorem allRows : rowSpan F (reduced a l) = rowSpan F l :=
  (echelon_correct l a.tests (fun x _ => a.separates x)).1

def back (j : Fin (reduced a l).length) : V := by
  have h : (reduced a l).get j ∈ u.range := by
    rw [← hl,← allRows a]
    exact Submodule.subset_span (List.get_mem _ _)
  exact h.choose

theorem back_eq (j : Fin (reduced a l).length) :
    u (back u a l hl j) = (reduced a l).get j := by
  have h : ∃ x, u x = (reduced a l).get j := by
    change _ ∈ u.range
    rw [← hl,← allRows a]
    exact Submodule.subset_span (List.get_mem _ _)
  exact h.choose_spec

def basis : Basis (Fin (reduced a l).length) F V := by
  have he : u ∘ back u a l hl = (reduced a l).get := funext (back_eq u a l hl)
  have hi : LinearIndependent F (u ∘ back u a l hl) := by
    rw [he]
    exact (echelon_correct l a.tests (fun x _ => a.separates x)).2
  apply Basis.mk (LinearIndependent.of_comp u hi)
  intro v _
  have hv : u v ∈ (Submodule.span F (Set.range (back u a l hl))).map u := by
    rw [Submodule.map_span,← Set.range_comp,he,← rowSpan_range,allRows,hl]
    exact ⟨v,rfl⟩
  obtain ⟨x,hx,he'⟩ := hv
  exact hu he' ▸ hx

theorem images :
    (Coordinates.fromBasis (basis u hu a l hl)).gens.map u = reduced a l := by
  simp only [Coordinates.fromBasis,basis,Basis.coe_mk,List.map_map,Function.comp_def,back_eq]
  exact List.map_get_finRange _

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
