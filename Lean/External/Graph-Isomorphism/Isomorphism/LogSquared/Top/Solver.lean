module

public import Isomorphism.LogSquared.Top.Uniform

@[expose] public section

/-!
# One ordinary solver with uniform work and call exponents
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

variable (a b k t : ℕ)

theorem fits : packetExponent ≤ (span depth + 1 + 2) * 42 :=
  (le_trans (show packetExponent ≤ span depth from Nat.le_add_left _ _) (show span depth ≤ span depth + 1 + 2 by omega)).trans
    (Nat.le_mul_of_pos_right _ (by decide))

def ordinary : Solver (policy A C) d (span depth) :=
  (allFrames main hd covers polar B r A C a b k).compile rfl fits t

theorem ordinary_correct : Correct (ordinary main hd covers polar B r A C a b k t) :=
  (allFrames main hd covers polar B r A C a b k).valid rfl fits t

def coefficient (r : Rates) (a b k f : ℕ) :=
  Cost.coefficient depth a (frameWork r a b k f)

def first (r : Rates) (a b k f t : ℕ) :=
  0 + ((span depth + 2)*t + (t + coefficient r a b k f))

def second (r : Rates) (a b k f t : ℕ) :=
  t + ((span depth + 1 + 2)*t + (Stair.price t +
    (HeightScale.visitExponent + coefficient r a b k f) + 1)) + 1

def requests (r : Rates) := Tree.calls (6 * Cost.requests depth (frameCalls r))

def source := max (Origin.Action.exponent (span depth) (span depth+1))
  (max Stair.exponent (Early.sources depth (span depth)))

theorem ordinary_priced :
    Priced (ordinary main hd covers polar B r A C a b k t)
      (first r a b k B.fee t) (second r a b k B.fee t) (requests r) source :=
  (allFrames main hd covers polar B r A C a b k).price rfl fits t

end GI.LogSquared.Wide.Top
end
