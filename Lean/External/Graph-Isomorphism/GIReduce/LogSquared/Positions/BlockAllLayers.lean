module

public import GIReduce.LogSquared.Positions.BlockSweep

@[expose] public section

/-!
# Full transport and the sum of squares for an adaptive filtration with presented grades
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

namespace Factory
variable {U x y} {b : ℕ} (D : U.Factory x y b) (f : ∀ q, D.Answer q)
variable [Finite G]
variable [Module.Finite k A]

def dims := ((D.solve).requests f).map D.dim

theorem dims_eq : D.dims f = D.spent f (finrank k A) le_rfl := by
  simp only [dims,solve,Query.requests_bind,Query.requests,List.append_nil,spent]

theorem price :
    squares (D.dims f) ≤ (b+4)*(finrank k Z)^2 ∧ ∀ n ∈ D.dims f, n ≤ finrank k Z := by
  rw [D.dims_eq]
  have he := D.prefix_price f _ le_rfl
  rwa [grade_all] at he

theorem row_price {m w : ℕ} (hm : finrank k Z ≤ m) (hb : b ≤ 2^w) :
    squares (D.dims f) ≤ 5*m^2*2^w ∧ ∀ n ∈ D.dims f, n ≤ m := by
  obtain ⟨hs,hn⟩ := D.price f
  have ht : 1 ≤ 2^w := Nat.one_le_two_pow
  refine ⟨hs.trans ?_,fun n he => (hn n he).trans hm⟩
  calc
    _ ≤ (5*2^w)*m^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hm 2)
    _ = _ := by ring

theorem complete :
    let r := D.solve.run f
    GI.FiniteAlgebra.Transport.answers r.answer =
      {g | U.move (Submodule.span A {x}) g = Submodule.span A {y}} ∧
      BudgetTest.Short r.answer ∧ squares (D.dims f) ≤ (b+4)*(finrank k Z)^2 ∧
        ∀ n ∈ D.dims f, n ≤ finrank k Z :=
  ⟨(D.solve.run f).sound,(D.solve.run f).short,D.price f⟩

end Factory

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

