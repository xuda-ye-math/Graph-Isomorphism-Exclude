module

public import GITheory.LogSquared.Positions.Cutoff
public import GITheory.LogSquared.Exceptional.ReeCover
public import GITheory.LogSquared.Exceptional.SplitCover
public import GITheory.LogSquared.Exceptional.DiagramCover
public import GITheory.FPT.Sporadic
public import GITheory.Group.Height.Outer.Ree.Solvable

@[expose] public section

/-!
# A uniform tuple length from the classification cover
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
open GI.Simple

/-- An absolute cutoff to which the bounded-factor argument applies. -/
def familyBound : ℕ := max (2^1024) (max (5^(248^2)) CFSG.sporadicOrder)

/-- Independent of the dimension, degree and input. -/
def familyCap : ℕ := max 14 (2 * familyBound)

set_option exponentiation.threshold 1024 in
theorem large_of_cfsg (h : CFSG) : LargeOuter familyBound := by
  intro S _ _ _ _ hh
  have hl : 2^1024 < Nat.card S := lt_of_le_of_lt (le_max_left _ _) hh
  rcases h.alternatives S with (ha | (hf | hp | hu | ho) | (hx | hz | hr | hw | hx' | hg)) | hi
  · obtain ⟨n,hn,⟨e⟩⟩ := ha
    have := alternating_outer_abelian (show 7 ≤ Nat.card (Fin n) by simpa using hn) e
    infer_instance
  · exact hf.outer_solvable
  · exact hp.outer_solvable
  · exact hu.outer_solvable
  · exact ho.outer_solvable_of_large hl
  · exact (hl.not_ge (hx.trans (by decide))).elim
  · exact hz.outer_solvable
  · exact hr.outer_solvable (lt_of_le_of_lt (by decide) hl)
  · exact Exceptional.ree_outer hw hl
  · exact Exceptional.split_outer hx' (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hh)
  · exact Exceptional.diagram_outer hg hl
  exact (hh.not_ge (hi.order.trans ((le_max_right _ _).trans (le_max_right _ _)))).elim

end Test

theorem tuple_of_cfsg {E V : Type} [Field E] [Finite E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (h : CFSG) : TupleTest Test.familyCap E V :=
  tuple_of_cutoff (Test.large_of_cfsg h)

end GI.LogSquared.Positions
end

