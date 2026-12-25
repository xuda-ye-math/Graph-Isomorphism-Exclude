module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Profile

@[expose] public section

/-!
# The ordinary comparison on a common subgroup is a smaller task

Use precisely the selected coordinates of the second side. Its
unselected rows have already paid a drop by the kernel comparison.
On each selected row quotienting out the last residual drops the height.
-/

namespace GI.Faithful.Linked.Presented.Common.Inside

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {C : x.Common} {A : x.Side}
    (h : C.Inside A) {Φ : ℝ} (R : Schedule A.projection Φ)

include h

theorem unselected (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (T : C.presented.Cuts) (i : Fin k) (hs : ¬ R.links.Selected i)
    (hn : Nontrivial (T.Child i)) : potential (T.Child i) + 1/64 ≤ Φ := by
  have ho := QuotientGroup.mk'_surjective (T.removed i)
  have : Nontrivial (C.presented.Source i) := ho.nontrivial
  have hu := Links.unselected R.cost hs (h.injective i).nontrivial
  have hh : height (C.presented.Source i) ≤ height (A.presented.Source i) :=
    height.le_iff.mpr (At.injective_of_estimates main estimates _ (h.injective i)
      (height.at_height _))
  have hp := potential.mono hn ((height.quotient (T.removed i)).trans hh)
    ((mass.image _ ho).trans (mass.injective _ (h.injective i)))
  exact (add_le_add_left hp _).trans hu

theorem cheap (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (T : C.presented.Cuts) (ha : ∀ i, T.select i = true ↔ R.links.Selected i)
    (P : Fin k → Type) [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hh : ∀ i, T.level i + 1 ≤ height (P i)) (hm : ∀ i, mass (A.presented.Source i) ≤ mass (P i))
    (hp : ∀ i, potential (P i) ≤ Φ) : T.Cheap Φ := by
  intro i hn
  by_cases hs : R.links.Selected i
  · have hw : residual (T.level i) (C.presented.Source i) ≤ T.removed i := by
      rw [Cuts.removed,ite_eq_left ((ha i).mpr hs)]
    have hb := quotient_drop (T.removed i) hw hn (hh i)
      ((mass.injective _ (h.injective i)).trans (hm i)) (hp i)
    linarith
  exact h.unselected R main estimates T i hs hn

end GI.Faithful.Linked.Presented.Common.Inside
