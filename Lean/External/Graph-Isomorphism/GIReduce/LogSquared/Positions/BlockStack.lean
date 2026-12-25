module

public import GIReduce.LogSquared.Positions.BlockProjective

@[expose] public section

/-!
# A single stacked cyclic instance for each live matrix block comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
open GI.FiniteAlgebra
variable {G : Type} [Group G]

structure Comparison (K G : Type) [Field K] [Group G] (c e r : ℕ) where
  T : Twisted K G c e
  correction : T.Correction
  pivot : Fin e
  source : Submodule K (Arrays K c e)
  target : Submodule K (Arrays K c e)
  stable : Invariant source
  stable' : Invariant target
  first : Basis (Fin r) K (columns source pivot)
  last : Basis (Fin r) K (columns target pivot)

namespace Comparison
variable {r : ℕ} (q : Comparison K G c e r)

def labels := {g | q.source.map (q.T.act g).toLinearMap = q.target}

open scoped GI.LogSquared.Positions.Mixed.Stack

def request := mixedSet
  (Stack.action (Fin r → K) (Twisted.projective q.correction q.pivot))
  (End K (Fin r → K)) (Stack.frame q.first) (Stack.frame q.last)

theorem request_eq : q.request = q.labels := by
  rw [request,Stack.label_set]
  ext g
  exact (map_columns (q.correction.ok g) q.pivot q.stable q.stable').symm.trans
    (correction_iff _ _ q.stable')

def restore (a : Stack.Reply q.request) : Stack.Reply q.labels :=
  ⟨a.answer,a.sound.trans q.request_eq,a.short⟩

theorem width (h : Embeds q.source) : r ≤ e := by
  have hl := column_rank q.stable q.pivot h
  rwa [finrank_eq_card_basis q.first,Fintype.card_fin] at hl

end Comparison

end Blocks

end Mixed
end GI.LogSquared.Positions
end

