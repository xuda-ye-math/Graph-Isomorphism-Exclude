module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Rows.Accounting
public import GITheory.Group.Height.Section.Closure

@[expose] public section

/-!
# Specialization to the outer height estimates

The residual and proper-projection tests require the classification
models and the local outer height bounds. Solvability of all outer
automorphism groups is an optional sufficient condition. The mass
allowance is stated separately, only for the actual rows.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Proper GI.Simple Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

section Estimates

include models estimates

theorem preserves (b : Bool) (r : x.Row b) (k : ℕ) :
    x.Preserves b r k :=
  residual.preserved_of_estimates models estimates (x.parent b r) k

theorem row_height (b : Bool) (r : x.Row b) :
    height (x.P b r) ≤ height (x.Parent b r) :=
  height.section_of_estimates models estimates (x.row_section b r)

theorem upper_drop (b : Bool) (r : x.Row b) (h : x.Contains b) :
    height (x.P b r ⧸ x.core b r h) < height (x.Parent b r) :=
  (height.le_iff.mpr (x.upper_at b r h (x.preserves models estimates b r _))).trans_lt
    (Nat.sub_lt (x.parent_height b r) Nat.one_pos)

theorem row_paid (b : Bool) (r : x.Row b) (h : x.Contains b) (a : x.Orbit b r) :
    Paid (height (x.Parent b r)) (x.coordinate b r h a) :=
  x.paid b r h a (x.preserves models estimates b r _)

theorem cheap (r : x.Row false) : Cheap (x.T false r) := by
  rcases x.first_type r with hi|hn
  · exact cheap_typeI hi
  by_cases hi : TypeI (x.T false r)
  · exact cheap_typeI hi
  exact fun U _ => proper_nonalt_of_estimates models estimates hn hi U

variable (r : x.Row false) (h : x.Contains false) {A : Subgroup (x.P false r)}

theorem first_dichotomy (ha : A ⊔ x.core false r h = ⊤) (hne : A ≠ ⊤) :
    height A < height (x.Parent false r) ∨ height A ≤ height (x.Parent false r) ∧
      2 * mass A + mass (x.core false r h) ≤ 2 * mass (x.P false r) :=
  x.proper_dichotomy false r h (x.preserves models estimates false r _)
    (x.preserves models estimates false r _) (x.cheap models estimates r) ha hne

theorem first_task {c : ℕ} (hc : c ≤ 16255)
    (ho : mass (Outer (x.T false r)) ≤ c * mass (x.T false r))
    (ha : A ⊔ x.core false r h = ⊤) (hne : A ≠ ⊤) (hnt : Nontrivial A) :
    potential A + 1/2^15 ≤ F.taskPotential :=
  x.proper_task false r h (x.preserves models estimates false r _)
    (x.preserves models estimates false r _) (x.cheap models estimates r)
    (C := 129+c) (by omega) (by omega) (x.row_scaled false r h ho) ha hne hnt

theorem first_potential
    (ho : ¬ NaturalAlternating (x.T false r) →
      Nat.card (MulAut (x.T false r)) ≤ Nat.card (x.T false r) ^ 2)
    (ha : A ⊔ x.core false r h = ⊤) (hne : A ≠ ⊤) (hnt : Nontrivial A) :
    potential A ≤ potential (x.Parent false r) - 1/512 := by
  have hp := x.parent_height false r
  have hu := x.upper_at false r h (x.preserves models estimates false r _)
  have hh := x.homogeneous false r h
  exact hh.proper ha hne hnt (x.cheap models estimates r) hu
    (fun a => by rw [Nat.sub_add_cancel hp]; exact x.row_paid models estimates false r h a)
    (hh.size (x.core_centralizer false r h) ho) (Nat.sub_add_cancel hp).le (x.row_mass false r)

end Estimates

theorem preserves_of_solvable (main : GI.CFSG.Factors) (outer : OuterSolvable.{0})
    (b : Bool) (r : x.Row b) (k : ℕ) : x.Preserves b r k :=
  x.preserves main (OuterBudget.Estimates.of_solvable outer).at_floor b r k

theorem late_total (h : x.Contains true) :
    ∑ r, mass (x.P true r) ≤ 130 * F.activeMass true := by
  apply x.sum_rows true h
  intro r
  have ht := (x.late_type r).1
  have ha : NaturalAlternating (x.T true r) :=
    ⟨_,le_trans (by decide : 7 ≤ 9) ht,(letters_mem (by omega : 5 ≤ letters (x.T true r))).2⟩
  exact (x.homogeneous true r h).size (x.core_centralizer true r h) (fun hn => (hn ha).elim)

theorem first_total (h : x.Contains false)
    (ho : ∀ r, ¬ NaturalAlternating (x.T false r) →
      Nat.card (MulAut (x.T false r)) ≤ Nat.card (x.T false r) ^ 2) :
    ∑ r, mass (x.P false r) ≤ 130 * F.activeMass false :=
  x.sum_rows false h fun r =>
    (x.homogeneous false r h).size (x.core_centralizer false r h) (ho r)

theorem combined_total (y : F.RowSource) (h : x.Contains false) (hy : y.Contains true)
    (ho : ∀ r, ¬ NaturalAlternating (x.T false r) →
      Nat.card (MulAut (x.T false r)) ≤ Nat.card (x.T false r) ^ 2) :
    (∑ r, mass (x.P false r)) + (∑ r, mass (y.P true r)) ≤ 130 * F.taskMass := by
  apply (Nat.add_le_add (x.first_total h ho) (y.late_total hy)).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ F.both_mass

end GI.Faithful.Ordinary.Frame.RowSource
