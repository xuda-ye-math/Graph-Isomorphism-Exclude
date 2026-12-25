module

public import Isomorphism.LogSquared.LinkRAM.Sites

@[expose] public section

/-! # Closing both affine support obligations from reached leaves -/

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

theorem legs (align : Alignment N h z A ha hr next)
    (sites : Sites N h E P f e z extra A next L) :
    Late.AffineSteps N h P f e z extra ∧ AffineLegs N h E P f e z L := by
  have first (q : GI.LogSquared.Affine.Raw.Item z.frame x.hd)
      (live : RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z) :
      Supported N h E P f e z extra ((Job.pending N h z).affine q) (L (asInput z) q) := by
    rw [align.original]
    exact confirm N h E P f e z extra q _ A ha (regular main z)
      (direct N h z next) hr (sites.original q live)
  have second (v) (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v) x.hd)
      (live : RawRemaining.double v (.affine q) ∈ asked N h P f e z) :
      Supported N h E P f e z extra ((Job.pending N h z).twice v q)
        (L ((asInput z).double v) q) := by
    rw [align.doubled]
    exact confirm N h E P f e z extra q _ A ha (copied main z v)
      (twice N h z next v) hr (sites.doubled v q live)
  exact ⟨⟨fun q hq => (first q hq).keeps,fun v q hq => (second v q hq).keeps⟩,
    ⟨fun q hq => (first q hq).covered,fun v q hq => (second v q hq).covered⟩⟩

end GI.LogSquared.Wide.Wire.Job.Link
end
