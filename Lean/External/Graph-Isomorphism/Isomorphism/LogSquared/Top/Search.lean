module

public import Isomorphism.LogSquared.Top.Threshold
public import GIReduce.Bound.LogSquared.CoreSearch.Install

@[expose] public section

/-!
# A comparison network with no external vector solver or search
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

universe i
open GI.Tasks
variable {z h i₀ : ℕ} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hp : 0 < e) (B : Cyclic.Block)


def funded (e b : ℕ) := max b (CoreSearch.rate e b)

/-- The same selector is used by the dialogue and its bit realization. -/
def selector (R : Frame j) (main : GI.CFSG) (r : Tables.Rates) (e w a k f : ℕ)
    {fee b : ℕ} (hf : fee ≤ Cost.workFee j b) :
    CoreSearch.Installed R e fee (Cost.workFee j (outer r e w a (funded e b) k f)) :=
  CoreSearch.install main hf ((le_max_right _ _).trans (le_max_left _ _))

def search (a k : ℕ) (hwid : ShortClass.degreePower+1 ≤ e)
    (hl : TerminalEntry.tablePower e ≤ w) (ht : RelativeLeaf.required e ≤ w)
    (hz : TerminalEntry.widthPower e ≤ w) :
    Network.{1} R main hd (Early.rules e w A C) w u e a (outer r e w a (funded e b) k B.fee)
      (countRate r e w) := by
  have h : b ≤ funded e b := le_max_left _ _
  exact threshold main A C hw hu fee r he (hf.trans (Cost.embed h h)) hr hd covers polar B
    a k hwid hl ht hz (selector R main r e w a k B.fee hf).run

end GI.LogSquared.Wide.Top
end
