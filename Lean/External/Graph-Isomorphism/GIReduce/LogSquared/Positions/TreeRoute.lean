module

public import GIReduce.LogSquared.Positions.TreeGate

@[expose] public section

/-!
# Restricting the recursive solver to interior ranks and large active images
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

open scoped Stack
attribute [local instance] productEq

abbrev Interior (n : ℕ) :=
  ∀ k, 0 < k → k < n → ∀ f g : Stack.Rows F V k,
    Function.Injective f → Function.Injective g →
      Stack.Reply (mixedSet (Stack.action (Fin k → F) (productAction D M))
        (End F (Fin k → F)) f g)

abbrev Large (n r t : ℕ) :=
  2^scanBits A w r t < labelCount D → t < r → rootCut D r t < initialMass D → Interior D M n

variable [DecidableEq F] (t : ℕ)

def cyclicRoute (solve : Large D M n r t) : Stack.Cyclic (productAction D M) n := by
  intro k hk f g hf hg
  by_cases he : k = 0 ∨ k = n
  · rw [Stack.extreme b _ f g hf hg he]
    exact Stack.whole (productDomain D) _ (product_top D)
  by_cases hl : labelCount D ≤ 2^scanBits A w r t
  · exact terminal D M b k hk f g hf hg
  have hi := Nat.lt_of_not_le hl
  have hp := large_scan D h t hi
  exact solve hi hp.1 hp.2 k (by omega) (by omega) f g hf hg

def affordable (hs : labelCount D ≤ 2^scanBits A w r t) :
    Large D M n r t := fun hl => False.elim (hl.not_ge hs)

omit [DecidableEq F] [DecidableEq G] [Fintype ι] in
theorem terminal_tests (hs : labelCount D ≤ 2^scanBits A w r t) :
    (scanLabels D).length ≤ 2^scanBits A w r t := (scan_length D).trans hs

end Chart

end Mixed
end GI.LogSquared.Positions
end

