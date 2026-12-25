module

public import Isomorphism.LogSquared.Top.Run

@[expose] public section

/-!
# Installing the homogeneous service with a polynomial request count
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : requirement e ≤ w)
    (hd : 5 ≤ d) (covers : CoverFacts) (polar : PolarFacts)
open scoped GI.LogSquared.Positions.Mixed.Chart

def serve (hg : GammaHat d N.G) (hl : Nat.clog 2 (Nat.card N.G) ≤ y.frame.topLog) :
    Equations.Service (N := N) (N.available hg) R (Early.rules e w A C) w u (capacity j e)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
  fun x hx => headMatch main y (Early.ready R A C hw hu) (N.available hg) hl
    (Hierarchy.atOrigin fee main he r hd hf) x (hx.trans (packet j hr))

def combined (b a t : ℕ) := b+a+1+t+1

include hf in
theorem add_cost (a t : ℕ) :
    fee + Cost.workFee j a + Cost.workFee j t ≤ Cost.workFee j (combined b a t) := by
  have h := LogSquaredBudget.sum (LogSquaredBudget.sum hf
    (le_refl (LogSquaredBudget a a j.measure d))) (le_refl (LogSquaredBudget t t j.measure d))
  exact h.trans (Cost.embed (by unfold combined; omega) le_rfl)

def cost (e : ℕ) (r : Tables.Rates) (w b : ℕ) :=
  combined b (Top.rate e scalarCoefficient tracePower) (Hierarchy.exponent r w b)

def leaf : Leaf y (Early.rules e w A C) w u
    (Cost.workFee j (cost e r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) := by
  intro p n hp P fp dp N hg hb hn hl ho D
  let Q := prepare D covers main polar hg hb hn ho
  let U := serve (N := N) main y A C hw hu fee r he hf hr hd hg hl
  exact VectorRoute.raise (provide hg Q U fee (fun x => charged hg hb hn x (Q x)))
    (add_cost fee hf _ _) le_rfl


end GI.LogSquared.Wide.Top
end
