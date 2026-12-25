module

public import GITheory.LogSquared.Positions.OneCentralizer

@[expose] public section

/-!
# Twice the order of one simple factor suffices without outer solvability
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}
variable {I S : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    [Nonempty I] {M : Subgroup (J ⧸ center J)} [M.Normal] (e : M ≃* (I → S))
    (c : Critical p)
include c e


theorem Critical.small_axis [Finite I] [Finite S]
    (hn : 3 ≤ n) (hb : 2 * Nat.card S ≤ n) :
    Sees p n := by
  have := c.primitive.1.nontrivial
  obtain ⟨D,_,hr⟩ := c.pieces_with_reps e
  by_cases h : D.perm.ker ≤ p.ker
  · exact D.three p c.onto h hn
  have hk := Simple.map_ker_eq_top p c.onto _ h
  obtain ⟨i,hi⟩ := D.one_centralizer c hk
  obtain ⟨f,hf⟩ := hr i
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  by_contra hfail
  obtain ⟨g,hg,hx,rfl⟩ := retain_tuple hk hfail hb (fun s => (f s).val v) t
  exact ht (hi g hg (D.orbit_centralizer i hv g hg (D.orbit_of_reps i v f hf g hx)))

end Test

end GI.LogSquared.Positions
end

