module

public import GIReduce.Bound.LogSquared.VisibleTable.Child

@[expose] public section

/-!
# Restoring the relative nonalternating merge in the cover
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Factors GI.Tables.Fixed.Joint
variable (y : Job s H) (hi : μ.ker ≤ D.embed.range)
    (hb : (μ.comp D.embed).ker ≤ y.B)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (ha : ¬ Simple.NaturalAlternating (Joint.Section.ofJob D y).seed.T)

def merge : Dialogue F c w u (Answer H) :=
  .charge fee ((child D h y hi hb main he ha).bind fun b =>
    .done (shrink D.base ((Builder.aligned y).restore D b)))

theorem merge_trace :
    let Q := merge D h fee y hi hb main he ha
    Q.localCost f = fee ∧ (Q.requests f).length ≤ (y.degree+2)^Factors.route ∧
      Compact s (Q.run f) ∧
      (Compatible y.source (entries y.c) → Row.Rows (μ.comp D.embed).ker y.c →
        Checks f Q → Exact (Q.run f) y.solutions) := by
  have ht := child_trace D h f y hi hb main he ha
  simp only [merge,Query.localCost,Query.localCost_bind,ht.1,Nat.add_zero,
    Checks,Query.requests,Query.requests_bind,List.append_nil,Query.run,Query.run_bind]
  refine ⟨?_,ht.2.1,shrink_compact _ _,fun hc hv ok => (shrink_exact _ _).trans ?_⟩
  · trivial
  exact (Builder.aligned y).restore_exact D hc (ht.2.2.2 hc hv ok)

end GI.LogSquared.Wide.VisibleTable
end
