module

public import GIReduce.LogSquared.Positions.TreePassiveCyclic

@[expose] public section

/-!
# Normalize the stacked comparison and the difference-space comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {k G : Type} [Field k] [Group G]

open scoped GI.LogSquared.Positions.Mixed.Stack

variable (k) {H F : Type} [Group H] [Field F] [Finite F] [Algebra k F]
    {c e r : ℕ} (q : Comparison F H c e r)

def stacked (φ : H →* G) (hi : Function.Injective φ) (seeds : Seeds H) :
    Cyclic k G (finrank k (Stack.Rows F (Fin c → F) r)) (Stack.Reply q.request) where
  H := H
  incl := φ
  injective := hi
  seeds := seeds
  F := F
  V := Stack.Rows F (Fin c → F) r
  C := End F (Fin r → F)
  task := q.normalized
  x := Stack.frame q.first
  y := Stack.frame q.last
  size := Module.finrank_mul_finrank k F _
  restore := q.fromNormalized

variable [Finite k] {W : Type} [AddCommGroup W] [Module k W] [Module.Finite k W]

def differenceJob (z : BudgetTest.Child k H W) (φ : H →* G) (hi : Function.Injective φ) (seeds : Seeds H) :
    Cyclic k G (finrank k W) z.Reply where
  H := H
  incl := φ
  injective := hi
  seeds := seeds
  F := k
  V := W
  C := z.B
  task := z.D
  x := z.source
  y := z.target
  size := by rw [finrank_self,one_mul]
  restore a := ⟨a.answer,a.sound,a.short⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end
