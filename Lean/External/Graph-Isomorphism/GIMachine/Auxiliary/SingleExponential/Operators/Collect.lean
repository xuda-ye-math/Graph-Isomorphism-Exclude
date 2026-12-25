module

public import GIMachine.Auxiliary.SingleExponential.Operators.Moving

@[expose] public section

/-!
# Resolving the first non-full table

Each restored entry is shortened in the common point stabilizer.
The transferred generators retain their length. The bounded table
therefore uses the original faithful letters throughout.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest
open Recursion

open GI.Faithful

namespace Queries

variable {G K C V : Type} [Group G] [DecidableEq G] [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {u n s p : ℕ} {ρ : RightAction G (Fin u)}
    {o : Fin u} {t : Fin u → G} (ht : ∀ i, ρ.act o (t i) = i)
    {B : Coefficients K (ρ.stabilizer o) C} {P : Anchor B V}
    {Q : Question P} {x y : Fin u → V}
    (W : Queries Q x y s n p)
    (π : G →* Perm s) (inj : Function.Injective π) (l : List G) (top : listGroup l = ⊤)
    (a : W.Reply)

def cell (i j : Fin u) : Output ((Chart.centered o t ht).table Q x y i j) :=
  let _ : Finite G := Finite.of_injective π inj
  Centers.translate o t ht Q x y i j (W.combine i j (a i j))

def problem : SmallTable.Problem where
  G := G
  s := s
  u := π
  faithful := inj
  gens := l
  top := top
  t := Centers.input (Chart.centered o t ht) Q x y (W.cell ht π inj a)
  bound := by
    intro i j b hb
    have bound := card_le_degree_pow (RightAction.ofPerm π)
      (by rw [RightAction.toPerm_ofPerm]; exact inj)
    rw [Nat.card_fin,← pow_two] at bound
    have small := ((W.cell ht π inj a i j).short b hb).trans bound
    exact ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp small).trans
      (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem resolved (S : SmallTable.Solver) :
    answers (S.run (W.problem ht π inj l top a)) = (Chart.centered o t ht).joint Q x y :=
  (S.good _).1.trans (Centers.solutions _ _ _ _ _)

def restore (S : SmallTable.Solver)
    (strict : (Chart.centered o t ht).joint Q x y ≠ Set.univ) :
    Components.Nonfull ((Chart.centered o t ht).joint P.exactTest x y) where
  answer := S.run (W.problem ht π inj l top a)
  contains := (Chart.keeps _ Q x y).trans (W.resolved ht π inj l top a S).symm.subset
  proper := fun h => strict ((W.resolved ht π inj l top a S).symm.trans h)

end Queries
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
