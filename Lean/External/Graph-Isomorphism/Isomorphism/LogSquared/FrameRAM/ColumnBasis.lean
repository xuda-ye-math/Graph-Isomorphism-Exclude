module

public import Isomorphism.LogSquared.FrameRAM.ColumnImage

@[expose] public section

/-! # Transport a suffix-selected basis to the comparison space without reordering it -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnRows
open ExtensionRows
variable {K C V : Type} [Field K] [AddCommGroup C] [Module K C] [AddCommGroup V] [Module K V]
    (f : C ≃ₗ[K] V) (xs : List C) {X : Submodule K V}
    (h : rowSpan K (xs.map f) = X)

theorem independent : LinearIndependent K (f ∘ (select K xs).get) :=
  (select_spec (K := K) xs).1.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)

include h in
theorem generated : Submodule.span K (Set.range (f ∘ (select K xs).get)) = X := by
  erw [Set.range_comp,← Submodule.map_span (f := f.toLinearMap),← rowSpan_range,
    (select_spec xs).2,← row_span_map]
  exact h

def chosen : Basis (Fin (select K xs).length) K X :=
  (Basis.span (independent f xs)).map (LinearEquiv.ofEq _ _ (generated f xs h))

theorem chosen_apply (i : Fin (select K xs).length) :
    (chosen f xs h i).val = f ((select K xs).get i) := by
  rw [chosen,Basis.map_apply,Basis.span_apply]
  rfl

include h in
theorem length : (select K xs).length = finrank K X := by
  rw [finrank_eq_card_basis (chosen f xs h),Fintype.card_fin]

def sized {r : ℕ} (e : finrank K X = r) : Basis (Fin r) K X :=
  (chosen f xs h).reindex (finCongr ((length f xs h).trans e))

theorem sized_apply {r : ℕ} (e : finrank K X = r) (i : Fin r) :
    (sized f xs h e i).val = f ((select K xs).get (i.cast ((length f xs h).trans e).symm)) := by
  rw [sized,Basis.reindex_apply]
  exact chosen_apply f xs h _

end ColumnRows

end GI.LogSquared.FrameRAM
end
