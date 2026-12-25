module

public import GIReduce.Bound.LogSquared.Factors.Active
public import GIReduce.Bound.LogSquared.Factors.Scope
public import GIReduce.Bound.LogSquared.Labels.Alternating
public import GIReduce.Table.Fixed.Coordinates.Locator

@[expose] public section

/-!
# Running the nonalternating procedure on an aligned merge

The seed, conjugates, active lists and stabilizer are computed from
the job. Neither a splitting nor an enumeration of a factor is input.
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

def route := Star.routePower 40008 (CFSG.Scale.outerPower+1)

def child : Dialogue F c w u (Answer (Builder.aligned y).acting) :=
  letI : Finite H := Finite.of_injective D.base.action D.base.injective
  let x := Joint.Section.ofJob D y
  power ((Builder.aligned y).nested D) x.action h.fits (active x.seed) main
    (simple_copies x.seed) ha (x.orbits.layer.positive x.a) (active_transitive x.seed)
    le_rfl he (le_refl 40008) ((Builder.aligned y).restricted D)

theorem child_trace :
    let Q := child D h main he y ha
    (Q.requests f).length ≤ (y.degree+2)^route ∧ Compact s (Q.run f) ∧
      (Compatible y.source (entries y.c) → Checks f Q → Exact (Q.run f)
        (Matches (Builder.aligned y).action (entries ((Builder.aligned y).restricted D)))) := by
  let : Finite H := Finite.of_injective D.base.action D.base.injective
  let x := Joint.Section.ofJob D y
  have ht := trace ((Builder.aligned y).nested D) x.action h.fits (active x.seed) main
    (simple_copies x.seed) ha (x.orbits.layer.positive x.a) (active_transitive x.seed)
    le_rfl he (le_refl 40008) ((Builder.aligned y).restricted D) f
  exact ⟨ht.1,ht.2.1,fun hc => ht.2.2 ((Builder.aligned y).compatible D hc).ternary⟩


end GI.LogSquared.Wide.Factors
end
