module

public import GIReduce.LogSquared.Positions.TreeRestore

@[expose] public section

/-!
# The reduced test is exactly the orbit test modulo induced units
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

def outsideSource : R.orbitSpan K x := ⟨x,R.source_mem K x⟩

variable {R K x y} [K.Normal] (q : Success R K x y)
    (E : R.Corrections ⊤ (R.orbitSpan K x))

def Success.unitSet : Set (sourceGroup R K x) :=
  {h | ∃ u : (induced C (R.orbitSpan K x))ˣ,
    u.val.val.unop ((E.lift h).val.unop (outsideSource R K x)) = q.inside}

theorem Success.restrict_hit (h : sourceGroup R K x) (hh : h ∈ q.reduced) :
    h ∈ q.unitSet E := by
  obtain ⟨c,hc⟩ := hh
  change R.move h.val c x = q.target at hc
  have hm := carry R K x h.val c
  rw [hc,q.target_span] at hm
  obtain ⟨u,hu⟩ := R.restrict_diff_unit (E.carries h) hm
  refine ⟨u,?_⟩
  change ((E.lift h).val * u.val.val).unop (outsideSource R K x) = _
  rw [Context.Corrections.lift,← hu]
  apply Subtype.ext
  rw [restrict_apply]
  exact hc

theorem Success.unitSet_eq [Module.Finite F C] : q.unitSet E = q.reduced := by
  apply Set.Subset.antisymm _ (q.restrict_hit E)
  rintro h ⟨u,hu⟩
  obtain ⟨c,hc⟩ := induced_unit C _ u
  refine ⟨E.coeff h * c,?_⟩
  change R.move h.val (E.coeff h * c) x = q.target
  have he := hc ((E.lift h).val.unop (outsideSource R K x))
  rw [hu,E.lift_apply] at he
  rw [R.move_coeff]
  exact he.symm

end Batch

end Mixed
end GI.LogSquared.Positions
end

