module

public import GIReduce.LogSquared.Positions.BlockLock
public import GIReduce.LogSquared.Positions.TreeVisits

@[expose] public section

/-!
# The scheduled block comparisons omit inconsistent shapes and zero ranks
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)

structure Shape (I : Type) where
  copies : I → ℕ
  width : I → ℕ
  degree : I → ℕ
  left : I → ℕ
  right : I → ℕ

variable (P : Shape I)

def Shape.size (i : I) := P.copies i * P.width i * P.degree i

def Shape.child (i : I) := P.copies i * P.left i * P.degree i

def Shape.run (i j : I) : Bool :=
  decide (P.copies i = P.copies j ∧ P.width i = P.width j ∧ P.degree i = P.degree j ∧
    P.left i = P.right j ∧ 0 < P.left i)

abbrev Request (I H : Type) := I × I × H

def pair (i j : I) : List (Request I H) :=
  if P.run i j then (reps D i j s).map (fun t => (i,j,t)) else []

def calls (l : List I) := l.flatMap fun i => l.flatMap (pair D s P i)

theorem pair_iff (i j : I) (z : Request I H) :
    z ∈ pair D s P i j ↔ P.run i j ∧ ∃ t ∈ reps D i j s, (i,j,t) = z := by
  unfold pair
  split <;> simp_all

theorem calls_iff (l : List I) (i j : I) (t : H) :
    (i,j,t) ∈ calls D s P l ↔ i ∈ l ∧ j ∈ l ∧ P.run i j ∧ t ∈ reps D i j s := by
  simp only [calls,List.mem_flatMap,pair_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hi,_,hj,hr,_,ht,rfl,rfl,rfl⟩
    exact ⟨hi,hj,hr,ht⟩
  · rintro ⟨hi,hj,hr,ht⟩
    exact ⟨i,hi,j,hj,hr,t,ht,rfl,rfl,rfl⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

