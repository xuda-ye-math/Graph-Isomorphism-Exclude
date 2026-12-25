module

public import Isomorphism.LogSquared.LinkRAM.Reached

@[expose] public section

/-! # The original and doubled affine entry frames -/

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
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open Track Equations Bilateral
open GI.Faithful.Ordinary.Frame.Mixed
variable {aa bb k t : ℕ} (A : GI.LogSquared.Affine.Irreducible x.d k)
    (ha : GI.LogSquared.Affine.Priced A aa bb)
    (hr : Equations.exponent l aa bb t ≤ b)
    (next : Equations.Both z (ordinaryCalls N h z) x.hd k (Cost.workFee x.j t) (Cost.limit x.j m))
    (L : AffineSpec)

abbrev direct := next z.frame (Mixed.Source.direct _) z.exact (regular main z)

abbrev twice (v : GeneratorCoset z.frame.Fiber) :=
  next (z.frame.originalFrame v) (Mixed.Source.copy _ v)
    (z.frame.original_top z.exact v) (copied main z v)

structure Alignment : Prop where
  original : ∀ q, (Job.pending N h z).affine q =
    (Equations.route go A ha (regular main z) (direct N h z next) q).price
      (Cost.embed hr hr) le_rfl
  doubled : ∀ v q, (Job.pending N h z).twice v q =
    (Equations.route go A ha (copied main z v) (twice N h z next v) q).price
      (Cost.embed hr hr) le_rfl

structure Sites : Prop where
  original : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z →
    Reached N h E P f e z extra q (L (asInput z) q) A (direct N h z next)
  doubled : ∀ v (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v) x.hd),
    RawRemaining.double v (.affine q) ∈ asked N h P f e z →
    Reached N h E P f e z extra q (L ((asInput z).double v) q) A (twice N h z next v)

end GI.LogSquared.Wide.Wire.Job.Link
end
