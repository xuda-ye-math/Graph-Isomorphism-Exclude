module

public import Isomorphism.LogSquared.LinkRAM.Programs

@[expose] public section

/-! # It suffices to record the residual calls that actually occur -/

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
variable {k t : ℕ} (A : Solver k)
    (next : Equations.Both z (ordinaryCalls N h z) x.hd k (Cost.workFee x.j t) (Cost.limit x.j m))
    (R : Residual k)

structure Needed : Prop where
  original : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z →
    ∀ (hl : ¬ Fits q k) t, (screen q).out = .inr t →
    let r := Equations.request q ⟨hl,t.2.down⟩ t.1
    Supported N h E P f e z extra (direct N h z next q r) (R (asInput z) q r)
  doubled : ∀ v (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v) x.hd),
    RawRemaining.double v (.affine q) ∈ asked N h P f e z →
    ∀ (hl : ¬ Fits q k) t, (screen q).out = .inr t →
    let r := Equations.request q ⟨hl,t.2.down⟩ t.1
    Supported N h E P f e z extra (twice N h z next v q r) (R ((asInput z).double v) q r)

theorem sites (need : Needed N h E P f e z extra next R) :
    Sites N h E P f e z extra (A x.d) next (policy x.d A R) := by
  constructor
  · intro q hq
    let y := asInput z
    refine ⟨compact x.d A R y q rfl,stopped x.d A R y q rfl,?_⟩
    intro hl t ht
    exact (need.original q hq hl t ht).imp (resume x.d A R y q rfl hl t ht)
  · intro v q hq
    let y := (asInput z).double v
    refine ⟨compact x.d A R y q rfl,stopped x.d A R y q rfl,?_⟩
    intro hl t ht
    exact (need.doubled v q hq hl t ht).imp (resume x.d A R y q rfl hl t ht)

end GI.LogSquared.Wide.Wire.Job.Link
end
