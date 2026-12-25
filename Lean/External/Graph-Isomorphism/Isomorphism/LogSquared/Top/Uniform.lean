module

public import Isomorphism.LogSquared.Top.Search
public import GIReduce.Bound.LogSquared.Wide.Controller

@[expose] public section

/-!
# Choosing all widths uniformly before the initial frame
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

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

open Focused
variable (main : GI.CFSG) (hd : 5 ≤ d) (covers : CoverFacts) (polar : PolarFacts)
    (B : Cyclic.Block) (r : Rates) (A C : Monomial)
open scoped GI.LogSquared.Positions.Mixed.Chart

def depth := ShortClass.degreePower + 1

def span (e : ℕ) :=
  Early.required e + requirement e + max GI.LogSquared.Models.orderPower 32 +
    TerminalEntry.tablePower e + RelativeLeaf.required e + TerminalEntry.widthPower e +
    packetExponent

def policy (A C : Monomial) := Early.rules depth (span depth) A C

def frameWork (r : Rates) (a b k f : ℕ) := outer r depth (span depth) a (funded depth b) k f

def frameCalls (r : Rates) := countRate r depth (span depth)

def allFrames (a b k : ℕ) :
    Networks.{1} main hd (policy A C) (span depth) (Early.sources depth (span depth))
      depth a (frameWork r a b k B.fee) (frameCalls r) := by
  have hw : Early.required depth ≤ span depth := by unfold span; omega
  have he : max GI.LogSquared.Models.orderPower 32 ≤ span depth + 1 := by unfold span; omega
  have hr : requirement depth ≤ span depth := by unfold span; omega
  have hl : TerminalEntry.tablePower depth ≤ span depth := by unfold span; omega
  have ht : RelativeLeaf.required depth ≤ span depth := by unfold span; omega
  have hz : TerminalEntry.widthPower depth ≤ span depth := by unfold span; omega
  intro j F _ _ _
  exact search main A C hw le_rfl (Cost.workFee j b) r he le_rfl hr hd covers polar B
    a k le_rfl hl ht hz

end GI.LogSquared.Wide.Top
end
