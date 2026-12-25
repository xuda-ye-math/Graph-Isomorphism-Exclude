module

public import Isomorphism.LogSquared.Top.Synchronized
public import Isomorphism.LogSquared.Top.RelativeSolve

@[expose] public section

/-!
# Install both sides of the cyclic cutoff with a single search interface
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

def threshold (a k : ℕ) (hwid : ShortClass.degreePower+1 ≤ e)
    (hl : TerminalEntry.tablePower e ≤ w) (ht : RelativeLeaf.required e ≤ w)
    (hz : TerminalEntry.widthPower e ≤ w)
    (select : VectorEntry.Search R e (Cost.workFee j (outer r e w a b k B.fee))) :
    Network.{1} R main hd (Early.rules e w A C) w u e a (outer r e w a b k B.fee)
      (countRate r e w) := by
  apply synchronized main A C hw hu fee r he hf hr hd covers polar B a k hwid select
  have hx : RelativeLeaf.totalWork e r w b ≤ outer r e w a b k B.fee :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hy : RelativeLeaf.fullCalls e r w ≤ countRate r e w :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let large : TerminalEntry.Large R e (Early.rules e w A C) w u
      (Cost.workFee j (RelativeLeaf.fullWork e r w b)) (Cost.limit j (countRate r e w)) := by
    intro p i q v _ P _ _ N M D S hn src _ path _ y
    let Y := RelativeLeaf.solved S main path hn A C hw hu he r hd hf hl ht hz covers polar k src y
    exact ⟨Y.body,Y.valid,Y.localCost,fun f => (Y.requests f).trans (at_limit j hy)⟩
  intro p i q v _ P _ _ N M D S hn src hs path y
  exact TerminalEntry.install large
    ((RelativeLeaf.total_priced j e r w b).trans (Cost.embed hx hx)) N M D S hn src hs path y

end GI.LogSquared.Wide.Top
end
