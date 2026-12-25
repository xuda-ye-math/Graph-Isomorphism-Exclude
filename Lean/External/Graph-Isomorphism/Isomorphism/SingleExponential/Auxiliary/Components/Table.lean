module

public import Isomorphism.SingleExponential.Auxiliary.Components.Entries
public import GIMachine.Auxiliary.SingleExponential.Components.Service

@[expose] public section

/-!
# Solving the table for one failed orbit

Successful entries are short in the original group, so the faithful
letters supply the bound required at the cell interface.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] [DecidableEq W] (q : Comparison p G X W) (o : q.Orbit)
    (r : o.Cells q.x.val q.y.val)

def problem : SmallTable.Problem where
  G := G
  s := Fintype.card X
  u := q.u
  faithful := q.faithful
  gens := q.gens
  top := q.top
  t := o.input q.x.val q.y.val r
  bound := by
    intro i j b hb
    let D : GI.Auxiliary.Normalization.Data q.π := ⟨q.D,q.inj⟩
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    calc
      _ ≤ (Fintype.card X).factorial := ((r i j).short b hb).trans D.order
      _ ≤ (Fintype.card X) ^ (Fintype.card X) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (Fintype.card X)) ^ (Fintype.card X) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((Fintype.card X)^2) := by rw [← pow_mul,pow_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.le_succ _) _)

def resolve (hf : q.Failed o) (S : SmallTable.Solver) : Nonfull q.goal :=
  o.restrict q.x.val q.y.val hf r (S.run (q.problem o r)) (S.good _)

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
