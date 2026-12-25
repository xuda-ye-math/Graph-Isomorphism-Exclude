module

public import GIReduce.LogSquared.Coordinates.PreSourceScan
public import GIReduce.LogSquared.Coordinates.AtlasChoice

@[expose] public section

/-!
# A single compatible table from replies priced without a module source

The size parameter n is supplied by the caller. The only slot condition
is numerical. In the coprime application all the local requests are light.
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)

namespace PreSource

variable [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)

    (hd : N.dimension ≤ n) (t q : ℕ) (ht : 0 < t)

abbrev ready (j : (joined C c main).I) := (searched C c main j hs).1.generated

def chartsAt (j : (joined C c main).I) : atlasAt C c main j (ready C c main hs j) :=
  readAtlas C c main j _

abbrev supplied (j : (joined C c main).I) :=
  extensionAt C c main j (ready C c main hs j)

abbrev Requests :=
  ∀ j, Replies C c main j (ready C c main hs j) (supplied C c main hs j)
    (chartsAt C c main hs j) (ticket C c main j (n := n) t q)

variable (B : Requests C c main hs t q)

def solve (v z : (joined C c main).W a) :
    Dispatch.Result (Genuine.solutions ((joined C c main).fixed a) v z)
      0 (tableWork d N.action.weight n t q) :=
  let out := (searched C c main a hs).1
  let localSolver := corrected C c main a _ (supplied C c main hs a)
    (chartsAt C c main hs a) t q hd (B a) v
  (Genuine.gather _ _ v z _ out.covers localSolver).relax (by
    rw [ticket,← mul_assoc]
    exact Nat.mul_le_mul_right _ (branch_price C c main a hs t ht))

def entries :
    MatchTable.Local (N := N) (joined C c main) (tableWork d N.action.weight n t q) := by
  intro x k
  apply MatchTable.numbered
  exact solve C c main _ hs hd t q ht B _ _

private theorem overhead (a b k l d m n : ℕ) :
    m^k * (GI.LogSquaredBudget a b (m+n) d * (m+n+2)^l) ≤
      GI.LogSquaredBudget a (b+k+l) (m+n) d := by
  unfold GI.LogSquaredBudget
  rw [pow_add (m+n+2) (b+k),pow_add (m+n+2) b k]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : m ≤ m+n+2) k)).trans ?_
  apply le_of_eq
  simp only [mul_assoc]
  rw [mul_left_comm ((m+n+2)^k),mul_left_comm ((m+n+2)^k)]

private theorem total (d m n t q : ℕ) :
    m^((132+widthPower)*2) * tableWork d m n t q ≤ correctedBudget d m n t q :=
  overhead (1024*t) (Row.polynomialPower*t) ((132+widthPower)*2)
    (ScalarRates.overhead q) d m n

set_option maxHeartbeats 900000 in
include hs hd ht B in
theorem leaf (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main hs hd t q ht B
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let A := joined C c main
  let L := entries C c main hs hd t q ht B
  exact ⟨(MatchTable.work A x L _ _ (bounds C c main).1).trans (total d N.action.weight n t q),
    MatchTable.correct A x L C.simple⟩

end PreSource
end Native
end

end GI.LogSquared.Coordinates
