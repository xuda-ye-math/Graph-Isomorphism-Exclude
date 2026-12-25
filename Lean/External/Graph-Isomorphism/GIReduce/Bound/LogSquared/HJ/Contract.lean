module

public import GIReduce.Bound.LogSquared.HJ.Reply
public import GIReduce.Bound.LogSquared.HJ.Price

@[expose] public section

/-!
# Specializing the inherited-decomposition string theorem

The premise unfolds the external string solver's state and answer on
the full domain. It is deliberately about an actual language function,
including its cost. Its proof is not supplied by the graph theorem.
-/

namespace GI.Faithful.Window.HJ
open Lang

def Windows (P : Program) (f a b : ℕ) : Prop :=
  ∀ (q : Task) (s : List (Perm q.n)), Prepared q s →
    FunAll P f (request q s) fun v cost =>
      readout q v ∧ cost ≤ LogSquaredBudget a b q.n q.n

theorem Strings.windows {P : Program} {f : ℕ} (h : Strings P f) :
    ∃ a b, Windows P f a b := by
  obtain ⟨a,K,m,ha,h⟩ := h
  obtain ⟨c,b,hp⟩ := price a K m ha
  refine ⟨c,b,fun q s hs => ?_⟩
  exact (h (rank q.n) q.n s (src q) (tgt q) (le_max_left _ _) hs.short
    (rank_ok _ _) (colours q)).mono fun v cost hv =>
      ⟨transport q hs hv.1, hp q s hs cost hv.2⟩

end GI.Faithful.Window.HJ
