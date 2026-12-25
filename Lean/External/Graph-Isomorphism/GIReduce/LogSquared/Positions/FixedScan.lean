module

public import GIReduce.LogSquared.Positions.FrameSearch
public import GIReduce.LogSquared.Positions.Selection
public import GITheory.LogSquared.Positions.UpperQuotient

@[expose] public section

/-!
# A single solvable list and a complete transversal for the fixed names
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Named
variable {G X I : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (A : Named G I) [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (D : Domain G X)
variable [Fintype I] (s : List G) (hs : listGroup s = ⊤)

open GI.LogSquared.Coordinates
variable (B : A.Catalogue)
    


open GI.Position.Batches

variable (r : ℕ)

def fixedGroup := A.core r ⊔ listGroup (Selection.pick D s)
def fixedList := D.reduce (A.coreList D s hs B r ++ Selection.pick D s)

theorem fixedList_eq :
    listGroup (A.fixedList D s hs B r) = A.fixedGroup D s r := by
  rw [fixedList,D.reduce_eq,listGroup_append,A.coreList_eq,fixedGroup]

theorem fixedMember (x : G) :
    D.member (A.fixedList D s hs B r) x = true ↔ x ∈ A.fixedGroup D s r := by
  rw [D.member_iff,A.fixedList_eq]

def fixedTails :=
  tails (A.fixedGroup D s r) (D.member (A.fixedList D s hs B r))
    (A.fixedMember D s hs B r) s (2^(Upper.fixedRate * A.dimensions))

variable [∀ i, Finite (A.E i)] {r : ℕ} (hpos : 0 < r) (widths : ∀ i, A.width i ≤ r) (main : CFSG)
include hpos widths main hs

omit [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)] in
theorem fixed_index (K : Subgroup G) [K.Normal] (hle : A.core r ≤ K) :
    (K ⊔ listGroup (Selection.pick D s)).index ≤ 2^(Upper.fixedRate * A.dimensions) := by
  have : Finite G := Finite.of_injective _ D.faithful
  obtain ⟨c⟩ := CompositionChain.exists_for (G ⧸ K)
  exact ((Selection.uniform D s hs).2.2 K c).trans (A.fixed_quotient main hpos widths K hle c)

theorem fixed_scan :
    Group.IsSolvable (listGroup (Selection.pick D s)) ∧
    (Selection.pick D s).length ≤ Fintype.card X^2 ∧
    (A.fixedList D s hs B r).length ≤ Fintype.card X^2 ∧
    RightCosets.Output (A.fixedGroup D s r) (A.fixedTails D s hs B r)
      (A.fixedList D s hs B r) ∧
    (A.fixedTails D s hs B r).length ≤ 2^(Upper.fixedRate * A.dimensions) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hi := A.fixed_index D s hs hpos widths main (A.core r) le_rfl
  have h := RightCosets.output (A.fixedGroup D s r) _ (A.fixedMember D s hs B r) s _ hs hi
  have hsel := Selection.uniform D s hs
  exact ⟨hsel.1,hsel.2.1,D.reduce_bound _,
    ⟨h.covers,h.distinct,A.fixedList_eq D s hs B r⟩,
    (RightCosets.count _ h.distinct h.covers).le.trans hi⟩

end Named
end GI.LogSquared.Positions
end

