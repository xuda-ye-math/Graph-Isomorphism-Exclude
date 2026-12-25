module

public import GIMachine.Auxiliary.SingleExponential.Operators.Resolve

@[expose] public section

/-!
# Moving-center reduction on a normalized frame

The stabilizer need not split over the three letter domains.
Its index is bounded by the number of centers. The trivial branch
also allows a nonempty ambient letter set or a singleton center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest
open Recursion

variable {q : Instance} {f : Recursion.Frame Forest.history q} {u : ℕ}
    {ρ : RightAction f.K (Fin u)} (o : Fin u)
    (t : Fin u → f.K) (ht : ∀ i, ρ.act o (t i) = i)
    (l : List (ρ.stabilizer o)) (top : listGroup l = ⊤)
    {K C V : Type} [Field K] [Finite K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K (ρ.stabilizer o) C} (P : Anchor B V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
    [Finite V] [Finite C]
    (x y : Fin u → V) (hx : ∀ i, P.read (x i) = 1) (hy : ∀ i, P.read (y i) = 1)
    (proper : ∃ i, P.centralizer (x i) ≠ ⊤)

omit [Finite V] [Finite K] [Finite C] in
theorem trivial_bound (h : Subsingleton f.K) (i : Fin u) :
    (P.ρ.action.stabilizer (x i)).index ≤ limit q.degree u := by
  have e : P.ρ.action.stabilizer (x i) = ⊤ := top_unique fun a _ =>
    (show a = 1 from Subtype.ext (h.elim _ _)).symm ▸ (P.ρ.action.stabilizer (x i)).one_mem
  rw [e,Subgroup.index_top]
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero
    (pow_ne_zero _ (by decide)) (Nat.ne_of_gt o.pos)))

def run : Forest.Displayed f → Outcome (Chart.centered o t ht) P x y q.degree n p
  | .trivial h => direct (Chart.centered o t ht) l top P b c x y hx hy proper
      (trivial_bound o P x h)
  | .product _ _ _ _ d lower _ => product (Chart.centered o t ht) l top P b c x y
      hx hy proper d lower (Centers.index ρ o) o

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
