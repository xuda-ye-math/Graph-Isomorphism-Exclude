module

public import Isomorphism.LogSquared.TupleRAM.Services
public import Isomorphism.LogSquared.RawRAM.Installed
public import Isomorphism.LogSquared.LocalRAM.PrefixSupport
public import GIReduce.Bound.LogSquared.Equations.Branches

@[expose] public section

/-! # Pairing chronological scripts with preservation of the network invariant -/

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

variable {Y : Type} {ok : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

structure Supported (D : Fragment go Y ok guard mass eqns work calls)
    (spec : Y → Script → Prop) : Prop where
  keeps : Keeps N h P f e z extra D
  covered : Covered N h E P f e z D spec

namespace Supported

variable {N h E P f e z extra} {D : Fragment (ordinaryCalls N h z) Y ok guard mass eqns work calls}
    {spec : Y → Script → Prop}

theorem price {p t : ℕ} (g : Supported N h E P f e z extra D spec)
    (hw : work ≤ p) (hc : calls ≤ t) :
    Supported N h E P f e z extra (D.price hw hc) spec :=
  ⟨g.keeps.price hw hc,Local.Supports.price g.covered hw hc⟩

theorem charge (g : Supported N h E P f e z extra D spec) (fee : ℕ) :
    Supported N h E P f e z extra (D.charge fee) spec :=
  ⟨g.keeps,Local.Supports.charge fee g.covered⟩

theorem imp {other : Y → Script → Prop} (g : Supported N h E P f e z extra D spec)
    (more : ∀ y s, spec y s → other y s) :
    Supported N h E P f e z extra D other :=
  ⟨g.keeps,Local.Supports.imp g.covered more⟩

end Supported

end GI.LogSquared.Wide.Wire.Job.Link
end
