module

public import GIReduce.Bound.LogSquared.VisibleTable.Slots

@[expose] public section

/-!
# Nonalternating child transport without bounding the presentation group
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

def child : Dialogue F c w u (Answer (Builder.aligned y).acting) :=
  letI : Finite H := D.finite
  let x := Joint.Section.ofJob D y
  power ((Builder.aligned y).nested D) h x.action
    (inside D _ hi (hb.trans y.kernel)) (indices D y hb) (fixed D _ (hb.trans y.kernel))
    (active x.seed) main (simple_copies x.seed) ha (x.orbits.layer.positive x.a)
    (active_transitive x.seed) le_rfl he (le_refl 40008) ((Builder.aligned y).restricted D)

theorem child_trace :
    let Q := child D h y hi hb main he ha
    Q.localCost f = 0 ∧ (Q.requests f).length ≤ (y.degree+2)^Factors.route ∧
      Compact s (Q.run f) ∧
      (Compatible y.source (entries y.c) → Row.Rows (μ.comp D.embed).ker y.c →
        Checks f Q → Exact (Q.run f)
        (Matches (Builder.aligned y).action (entries ((Builder.aligned y).restricted D)))) := by
  let : Finite H := D.finite
  let x := Joint.Section.ofJob D y
  have ht := power_trace ((Builder.aligned y).nested D) h f x.action
    (inside D _ hi (hb.trans y.kernel)) (indices D y hb) (fixed D _ (hb.trans y.kernel))
    (active x.seed) main (simple_copies x.seed) ha (x.orbits.layer.positive x.a)
    (active_transitive x.seed) le_rfl he (le_refl 40008) ((Builder.aligned y).restricted D)
  refine ⟨?_,ht.1,ht.2.1,fun hc hv => ht.2.2 ((Builder.aligned y).compatible D hc).ternary
    (rows D (Builder.aligned y) hc hv)⟩
  exact power_cost ((Builder.aligned y).nested D) h f x.action
    (inside D _ hi (hb.trans y.kernel)) (indices D y hb) (fixed D _ (hb.trans y.kernel))
    (active x.seed) main (simple_copies x.seed) ha (x.orbits.layer.positive x.a)
    (active_transitive x.seed) le_rfl he (le_refl 40008) ((Builder.aligned y).restricted D)

end GI.LogSquared.Wide.VisibleTable
end
