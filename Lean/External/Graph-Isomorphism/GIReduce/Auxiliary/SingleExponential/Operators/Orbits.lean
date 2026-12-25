module

public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly

@[expose] public section

/-!
# A table cell from a bounded source orbit

Only the stabilizer of the current source vector is used to prune
labels. Each of its right cosets is entirely retained or entirely
rejected by the specified test at its representative.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position.BudgetTest
open GI.Auxiliary.Normalization GI.Position.Batches


variable {K H C V : Type} [Field K] [Group H] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} (P : Anchor B V)
    (l : List H) (top : listGroup l = ⊤) (x y : V)
    (N : ℕ) (bound : (P.ρ.action.stabilizer x).index ≤ N)

open Classical in
def fixes (g : H) := decide (P.ρ.act g x = x)

open Classical in
theorem fixes_iff (g : H) :
    fixes P x g = true ↔ g ∈ P.ρ.action.stabilizer x :=
  decide_eq_true_iff

variable [Finite H]

def packet : Packet (P.ρ.action.stabilizer x) l.length :=
  Packet.build _ (fixes P x) (fixes_iff P x) l top N bound

def directCell (test : List H → H → Bool) (ok : MembershipSpec test) :
    Output (P.exactTest.solutions x y) := by
  let z := packet P l top x N bound
  refine merge z.tails z.covers (fun i => constant z.gens
    (P.exactTest.solutions x y) (z.tails.get i)) ?_ test ok (P.exactTest.ternary _ _)
  intro i
  apply constant_exact _ z.top
  intro g hg
  apply P.exactTest.drop
  refine ⟨1,?_⟩
  change P.move g 1 x = x
  rw [Anchor.move,inv_one,Units.val_one,P.right_one,P.left_one]
  exact hg

end GI.Auxiliary.SingleExponential.Operators.Centers
