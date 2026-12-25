module

public import GIReduce.LogSquared.Coordinates.NativePrice
public import GIReduce.LogSquared.Coordinates.AtlasChoice

@[expose] public section

/-!
# A single matching table conditional only on the local extensions and mixed answers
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

variable [Fintype (Whole C c main (orbits C))]
    {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) (hd : N.dimension ≤ n)
    (t q : ℕ) (ht : 0 < t)

abbrev ready (j : (joined C c main).I) := (searched C c main j S π hπ hn).1.generated

def chartsAt (j : (joined C c main).I) : atlasAt C c main j (ready C c main S π hπ hn j) :=
  readAtlas C c main j _

variable (T : ∀ j, Extension C c main j (ready C c main S π hπ hn j))

abbrev ScalarResponses :=
  ∀ j, Replies C c main j (ready C c main S π hπ hn j) (T j)
    (chartsAt C c main S π hπ hn j) (ticket C c main j (n := n) t q)

variable (B : ScalarResponses C c main S π hπ hn t q T)

def entries :
    MatchTable.Local (N := N) (joined C c main) (tableWork d N.action.weight n t q) := by
  intro x k
  apply MatchTable.numbered
  exact complete C c main _ _ (T _) _ t q hd S π hπ hn ht (B _) _ _

def correctedBudget (d m n t q : ℕ) :=
  GI.LogSquaredBudget (1024*t)
    (Row.polynomialPower*t + (132+widthPower)*2 + ScalarRates.overhead q) (m+n) d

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

include S hπ hn hd ht T B in
theorem corrected_leaf (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main S π hπ hn hd t q ht T B
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) := by
  let A := joined C c main
  let L := entries C c main S π hπ hn hd t q ht T B
  exact ⟨(MatchTable.work A x L _ _ (bounds C c main).1).trans (total d N.action.weight n t q),
    MatchTable.correct A x L C.simple⟩

end Native
end

end GI.LogSquared.Coordinates
