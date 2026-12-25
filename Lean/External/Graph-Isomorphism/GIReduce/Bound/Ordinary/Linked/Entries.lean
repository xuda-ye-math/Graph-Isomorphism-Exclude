module

public import GIReduce.Bound.Ordinary.Linked.Test
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Projecting entries and recovering selected elements

Entry cosets remain in the cover for lifting. The compatible table
contains only their projections, shortened before the compatibility
test. A partial answer can be empty without any special convention
on the distinguished lift.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (M : Fin k → Fin k → Answer G)

def GoodEntries : Prop := ∀ i j, values (M i j) = t.cell i j

def project (i j : Fin k) : Answer Q :=
  Tables.shrink t.numbered ((M i j).map (GeneratorCoset.project t.S.top))

theorem projected (h : t.GoodEntries M) : Tables.entries (t.project M) = t.matrix := by
  funext i j
  rw [Tables.entries,project,Tables.shrink_exact,projected_solutions]
  exact congrArg (Set.image t.S.top) (h i j)

theorem compact (i j : Fin k) : Tables.Compact s (t.project M i j) :=
  Tables.shrink_compact _ _

def passes := validate t.numbered t.S.rows (t.project M)

theorem passes_of_good (h : t.GoodEntries M) : t.passes M = true := by
  rw [passes,validate_iff,t.projected M h]
  exact t.S.compatible _ _

def table (h : t.passes M = true) : Tables.Input Q :=
  checked t.numbered t.S.rows (t.project M) h

theorem table_exact (h : t.passes M = true) (hg : t.GoodEntries M) :
    (t.table M h).solutions = Matches t.S.rows t.matrix :=
  congrArg (Matches t.S.rows) (t.projected M hg)

def select (z : Answer G) (q : Q) : G :=
  match z with
  | none => 1
  | some u => (t.lift u.generators).representative u.rep q

theorem select_exact (z : Answer G) (q : Q) (h : q ∈ t.S.top '' values z) :
    t.select z q ∈ values z ∧ t.S.top (t.select z q) = q := by
  cases z with
  | none =>
    obtain ⟨_,hg,_⟩ := h
    contradiction
  | some u =>
    change q ∈ t.S.top '' RightSet (listGroup u.generators) u.rep at h
    rw [project_coset] at h
    exact ⟨(t.lift _).representative_mem h,(t.lift _).representative_maps h⟩

def operations : Operations G Q (Fin k) where
  lift := t.pick
  entry i j := t.select (M i j)
  adjust := t.adjust

theorem operations_correct (hi : t.S.Independent) (h : t.GoodEntries M) :
    t.S.Correct t.source t.target (t.operations M) where
  lift := t.pick_top
  entry i j q hq := by
    have he : q ∈ t.S.top '' values (M i j) := by rw [h i j]; exact hq
    obtain ⟨hg,ht⟩ := t.select_exact _ _ he
    exact ⟨(h i j).le hg,ht⟩
  adjust i g hg := ⟨t.adjust_mem i g,t.adjust_eq hi _ _ hg⟩

def coverNumbered : Numbered m m G where
  action := t.cover
  injective := t.faithful
  gens := t.generators
  generated := t.generated
  classBound := GammaHat.of_injective _ t.faithful (GammaHat.perm (by simp))

end GI.Faithful.Linked.Input
