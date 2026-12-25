module

public import GIReduce.Bound.LogSquared.Factors.Route

@[expose] public section

/-!
# Nonalternating comparisons in the original ambient group
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

open GI.Tables.Fixed.Joint
variable {S} (h : Labels.Margin S F c w u N) (main : GI.CFSG)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (y : Job s H) (ha : ¬ Simple.NaturalAlternating (Joint.Section.ofJob D y).seed.T)
    (f : Inputs F c w u)

theorem child_cost : (child D h main he y ha).localCost f = 0 := by
  dsimp only [child,power]
  refine (Gate.cost h.fits.cap f _).trans ?_
  unfold Star.Flags.Parts.cataloguePower Star.Flags.Parts.runPower Star.Flags.Parts.matchPower
    Star.Flags.Parts.listed
  apply Star.follow_fee _ _ _ ((SplitFrame.noSurcharge h.fits).pull _)

def merge (fee : ℕ) : Dialogue F c w u (Answer H) :=
  .charge fee ((child D h main he y ha).bind fun b =>
    .done (shrink D.base ((Builder.aligned y).restore D b)))

theorem merge_trace (fee : ℕ) :
    let Q := merge D h main he y ha fee
    Q.localCost f = fee ∧ (Q.requests f).length ≤ (y.degree+2)^route ∧ Compact s (Q.run f) ∧
      (Compatible y.source (entries y.c) → Checks f Q → Exact (Q.run f) y.solutions) := by
  have ht := child_trace D h main he y ha f
  simp only [merge,Query.localCost,Query.localCost_bind,child_cost,Nat.add_zero,
    Checks,Query.requests,Query.requests_bind,List.append_nil,Query.run,Query.run_bind]
  refine ⟨True.intro,ht.1,shrink_compact _ _,fun hc ok => (shrink_exact _ _).trans ?_⟩
  exact (Builder.aligned y).restore_exact D hc (ht.2.2 hc ok)

end GI.LogSquared.Wide.Factors
end
