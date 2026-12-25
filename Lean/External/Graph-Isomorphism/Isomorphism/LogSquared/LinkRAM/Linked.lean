module

public import Isomorphism.LogSquared.LinkRAM.Origin

@[expose] public section

/-! # Discharging the comparison, affine retention and transcript clauses together -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe i
open Track Equations Bilateral Focused
variable {l w u a b m j k aa bb t : ℕ} {x : Wire.Job} {main : GI.CFSG}
    (fee : ℕ) (r : GI.Tables.Rates) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required l ≤ w) (hu : Early.sources l w ≤ u)
    (hf : fee ≤ Cost.workFee x.j j)
    (hs : Hierarchy.comparisonWork r l w a j ≤ b)
    (hc : Hierarchy.comparisonCalls r l w ≤ m)
    (N : Net.{i} x main (Early.rules l w A C) w u l a b m)
    (h : Stair.Hard x.F x.hd (Early.rules l w A C))
    (z : x.OrdinaryAt l) (hp : 0 < l)
    (D : GI.LogSquared.Affine.Irreducible x.d k)
    (ha : GI.LogSquared.Affine.Priced D aa bb)
    (hr : Equations.exponent l aa bb t ≤ b)
    (next : Equations.Both z (ordinaryCalls N h z) x.hd k (Cost.workFee x.j t) (Cost.limit x.j m))

local notation "go" => ordinaryCalls N h z

local notation "onRoute" => Job.pending N h z =
  Equations.pending fee r a main z A C he hw hu hf go x.hd hp D ha hs hc hr next

variable (E : AuxWire N.X) (P : Projections (Early.rules l w A C) w)
    (f : Responses) (e : ℕ) (extra : N.X.Job → Prop) (L : AffineSpec)

theorem linked (eq : onRoute)
    (sites : Sites N h E P f e z extra D next L) :
    Late.Uses N h z (Late.origin (x := x) fee r a main A C he hw hu hf hs hc) ∧
    Late.AffineSteps N h P f e z extra ∧ AffineLegs N h E P f e z L :=
  ⟨use_origin fee r A C he hw hu hf hs hc N h z hp D ha hr next eq,
    legs N h E P f e z extra D ha hr next L
      (align fee r A C he hw hu hf hs hc N h z hp D ha hr next eq) sites⟩

end GI.LogSquared.Wide.Wire.Job.Link
end
