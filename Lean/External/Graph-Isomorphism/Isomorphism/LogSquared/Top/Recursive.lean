module

public import Isomorphism.LogSquared.Top.Dispatch
public import Isomorphism.LogSquared.Top.Staged
public import Isomorphism.LogSquared.Top.Matched
public import GIReduce.Bound.LogSquared.VectorEntry.Recursive

@[expose] public section

/-!
# A closed family of vector children and synchronized attachments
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

def recursive (a k : ℕ) (hwid : ShortClass.degreePower+1 ≤ e)
    (select : VectorEntry.Search R e (Cost.workFee j (outer r e w a b k B.fee)))
    (stop : VectorEntry.TerminalService R e (Early.rules e w A C) w u
      (Cost.workFee j (outer r e w a b k B.fee)) (Cost.limit j (countRate r e w)))
    (attach : VectorEntry.Attached R e hd (Early.rules e w A C) w u
      (Cost.workFee j (Cost.coefficient e a (outer r e w a b k B.fee)))
      (Cost.limit j (Cost.requests e (countRate r e w)))) :
    Network.{1} R main hd (Early.rules e w A C) w u e a (outer r e w a b k B.fee)
      (countRate r e w) :=
  matched main A C hw hu fee r he hf hr hd covers polar B a k hwid
    (VectorEntry.close main fee (hf.trans (Cost.embed (le_max_left _ _) (le_max_left _ _)))
      select stop attach)

end GI.LogSquared.Wide.Top
end
