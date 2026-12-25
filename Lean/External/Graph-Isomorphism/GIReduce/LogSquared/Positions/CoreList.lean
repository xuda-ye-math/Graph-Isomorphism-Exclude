module

public import GIReduce.LogSquared.Positions.Derived

@[expose] public section

/-!
# One generator list for the small-movement join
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

def terminalAt (x : A.Frame) :=
  Terminal.derive D (A.test x) (A.testList D x s) (A.testList_eq D hs x)

theorem terminalAt_eq (x : A.Frame) :
    listGroup (A.terminalAt D s hs x) = Terminal.last (A.test x) (Fintype.card X^2) :=
  Terminal.derive_eq _ _ _ _

variable (B : A.Catalogue) (r : ℕ)

def coreList := Terminal.merge D (A.terminalAt D s hs) (B.frames (4*r))

theorem coreList_eq : listGroup (A.coreList D s hs B r) = A.core r := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hm := card_le_degree_pow _ D.faithful
  rw [Nat.card_eq_fintype_card (α := X),← pow_two] at hm
  rw [coreList,Terminal.merge_eq,← B.join r _ hm,generated]
  exact iSup_congr fun x => iSup_congr fun _ => A.terminalAt_eq D s hs x

theorem core_size : (A.coreList D s hs B r).length ≤ Fintype.card X^2 :=
  Terminal.merge_bound _ _ _

end Named

end GI.LogSquared.Positions
end

