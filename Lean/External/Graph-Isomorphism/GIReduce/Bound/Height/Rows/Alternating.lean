module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Rows.Classified
public import GITheory.Group.Height.Alignment.Alternative

@[expose] public section

/-!
# The support alternative on actual second-stage row projections

The near-full case is stated using the actual terminal residual of
the projected side. All supported permutations lift simultaneously.
The other case loses a full 1/32 before any later support comparison.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (r : x.Row true) (h : x.Contains true)

def IndependentSupport (A : Subgroup (x.P true r)) : Prop :=
  ∃ (e : x.T true r ≃* alternatingGroup (Fin (letters (x.T true r))))
    (hw : residual (height (x.Parent true r)-1) A ≤ (x.core true r h).comap A.subtype)
    (s : ℕ) (u : x.Orbit true r → Finset (Fin (letters (x.T true r)))),
    Independent (x.coordinate true r h) e hw s u

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include main estimates

theorem late_alternative {A : Subgroup (x.P true r)} (ha : A ⊔ x.core true r h = ⊤)
    (hn : Nontrivial A) :
    potential A + 1/32 ≤ potential (x.Parent true r) ∨ x.IndependentSupport r h A := by
  have hp := x.parent_height true r
  obtain ⟨ht,ht'⟩ := x.late_type r
  exact Alignment.supplement main estimates ((by decide : 5 ≤ 9).trans ht) ht'
    (x.homogeneous true r h) ha (x.core_centralizer true r h)
    (x.upper_at true r h (x.preserves main estimates true r _))
    (fun a => by rw [Nat.sub_add_cancel hp]; exact x.row_paid main estimates true r h a)
    hn (Nat.sub_add_cancel hp).le (x.row_mass true r)

theorem late_side (A : (x.presented true).Side) (ha : x.Aligned true A)
    (hn : Nontrivial (A.row r)) :
    potential (A.row r) + 1/32 ≤ F.taskPotential ∨ x.IndependentSupport r h (A.row r) :=
  (x.late_alternative r h main estimates (x.supplement true r h A ha) hn).imp_left
    fun he => he.trans (F.part_potential _)

end GI.Faithful.Ordinary.Frame.RowSource
