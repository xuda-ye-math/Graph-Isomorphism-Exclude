module

public import GIReduce.Abelian.Types.RowsAnswer
public import GIReduce.Table.Entries

@[expose] public section

/-!
# One numbered table for arbitrary synchronized rows

The projected cells retain the old generator bound, independent of
their correctness. Numbering and projecting commute with matching.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)
    (M : I → I → Tables.Answer G) {n : ℕ} (e : I ≃ Fin n)

def numbered : RightAction Q (Fin n) where
  act i q := e (S.action.act (e.symm i) q)
  act_one i := by rw [RightAction.act_one,Equiv.apply_symm_apply]
  act_mul i q r := by rw [RightAction.act_mul,Equiv.symm_apply_apply]

def project (p : Projection H Q) (i j : Fin n) :=
  (M (e.symm i) (e.symm j)).map (GeneratorCoset.project p.π)

theorem project_length (m : ℕ) (h : ∀ i j u, M i j = some u → u.generators.length ≤ m)
    (i j : Fin n) (u : GeneratorCoset Q) (hu : project M e p i j = some u) :
    u.generators.length ≤ m := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [GeneratorCoset.project,List.length_map]
  exact h _ _ w hw

variable (h : S.Exact M)

include h in
theorem project_exact (i j : Fin n) :
    Tables.entries (project M e p) i j = S.projected (e.symm i) (e.symm j) := by
  rw [Tables.entries,project,GI.Faithful.projected_solutions,h]
  rfl

include h in
theorem numbered_compatible :
    Compatible (S.numbered e) (Tables.entries (project M e p)) := by
  constructor
  · intro i j q hq
    rw [S.project_exact M e h] at hq
    exact (congrArg e (S.projected_compatible.moves hq)).trans (e.apply_symm_apply j)
  · intro i i' j j' g k l hg hk hl
    rw [S.project_exact M e h] at hg hk hl ⊢
    exact S.projected_compatible.ternary hg hk hl

def input : Tables.Input Q where
  rows := n
  action := S.numbered e
  cell := project M e p
  compatible := S.numbered_compatible M e h

theorem input_eq : (S.input M e h).solutions = Matches S.action S.projected := by
  simp only [Tables.Input.solutions,input]
  ext q
  constructor
  · intro hq i
    have hi := hq (e i)
    simp only [S.project_exact M e h,numbered,Equiv.symm_apply_apply] at hi
    exact hi
  · intro hq i
    rw [S.project_exact M e h,numbered,Equiv.symm_apply_apply]
    exact hq _

end GI.Abelian.Types.Projection.Rows
