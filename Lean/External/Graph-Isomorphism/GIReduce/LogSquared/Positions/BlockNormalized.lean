module

public import GIReduce.LogSquared.Positions.BlockStack
public import GITheory.Position.Batches.Ordinary.Normalize

@[expose] public section

/-!
# Normalize the identity lift before requesting a stacked child
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module GI.FiniteAlgebra
namespace Comparison
variable {K G : Type} [Field K] [Group G] {c e r : ℕ} (q : Comparison K G c e r)
open scoped GI.LogSquared.Positions.Mixed.Stack

def normalized := Stack.context (Fin r → K)
  (Ordinary.normalize (Twisted.projective q.correction q.pivot)) (Ordinary.lift_one _)

def normalizedSet := mixedSet q.normalized.action (End K (Fin r → K))
  (Stack.frame q.first) (Stack.frame q.last)

theorem normalized_eq : q.normalizedSet = q.request := by
  unfold normalizedSet normalized Stack.context
  simp only [request,Stack.label_set]
  ext g
  exact congrArg (fun W => W = columns q.target q.pivot)
    (Ordinary.normalize_subspaces (Twisted.projective q.correction q.pivot) g
      (columns q.source q.pivot)) |>.to_iff

def fromNormalized (a : Stack.Reply q.normalizedSet) : Stack.Reply q.request :=
  ⟨a.answer,a.sound.trans q.normalized_eq,a.short⟩

end Comparison

end Blocks

end Mixed
end GI.LogSquared.Positions
end

