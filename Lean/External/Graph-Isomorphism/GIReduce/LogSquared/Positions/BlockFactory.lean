module

public import GIReduce.LogSquared.Positions.BlockLayerStep

@[expose] public section

/-!
# Local data required by the filtration driver, with a separate presentation for each live coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

structure Factory (b : ℕ) where
  generators : List G
  generate : listGroup generators = ⊤
  short : 2^generators.length ≤ Nat.card G
  present : ∀ t : U.Ticket x y, Presentation t.input b
  intersect : ∀ (t : U.Ticket x y) (q : Pair (Tail.group t.coset)), q.Reply

namespace Factory
variable {U x y} {b : ℕ} (D : U.Factory x y b)

abbrev Job := (t : U.Ticket x y) × (D.present t).Job

abbrev Answer (q : D.Job) := (D.present q.1).Answer q.2

def dim (q : D.Job) := (D.present q.1).dim q.2

def tag (t : U.Ticket x y) (q : (D.present t).Job) :
    Query D.Answer ((D.present t).Answer q) := .ask ⟨t,q⟩ Query.done

def initial : Stack.Reply (U.solutionsAt x y 0) :=
  ⟨GI.Tables.Subset.whole D.generators,
    (GI.Tables.Subset.whole_correct D.generate).trans (U.approx_zero _ _).symm, by
      rintro c he
      cases he
      exact D.short⟩

def step [Finite G] (t : U.Ticket x y) :
    Query D.Answer (Stack.Reply (U.solutionsAt x y (t.depth+1))) :=
  (((D.present t).plan (D.intersect t)).substitute (D.tag t)).bind fun r => .done (t.lift r)

end Factory

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

