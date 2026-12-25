module

public import Isomorphism.LogSquared.LinearRAM.HeadCall

@[expose] public section

/-! # Identifying the permitted local table with the root table provider -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open GI.Faithful.Ordinary.Elementary GI.FiniteAlgebra.Transport
open GI.LogSquared.Wide.Principal
attribute [local instance] Task.finiteImage
variable {g : Internal x.d} {H : Frame g} (q : Item H x.hd)
    (ha : ¬ q.task.topOnly H) (ht : H.Exact) (hs : Mixed.Source z.frame H)
    (A : q.task.LinearPorts H q.inside ha (Track.family x.F l N.X) (Sum.inl z))
    {n work calls : ℕ} (U : Focused.Early.Space x.F c w u n l)
    (T : Focused.TablesAt x.F c w u n work calls)
    (hm : (GI.Faithful.Ordinary.Matching.packet Available.extent).eval (Scales.mk x.d).P g.measure ≤ n)

local notation "plan" => schedule go q ha main ht hs A U T hm
local notation "record" => Logged N h E P f e z extra
local notation "one" => ticket N h E P f e z
local notation "keep" => anchor N h extra
local notation "dest" => nodeAt N h z

local notation "scriptAt" => path N h E P f e z q ha ht hs A U T hm
local notation "supply" => x.supply P f e

open GI.LogSquared.Wide.Focused
variable (fee : ℕ) (I : q.task.LinearTable H) (hi : q.task.Permitted H ht I)
local notation "office" => Sweep.Station.port (Job.Late.station N h E P f e U T fee)
local notation "num" => q.task.orbitNumbered H ht
local notation "matcher" => matching q main ht hs U T hm I hi

def actual (allow : q.task.Permitted H ht I) : Head office where
  G := (q.task.top H).range
  degree := H.degree
  R := num
  I := I
  bound := le_trans allow hm
  margin :=
    (Equations.headCapacity main z U ((q.task.top_size H ht).trans hs.top)).fits
      (Equations.head num (Early.letters x.F)) I (le_trans allow hm)

include hi in
theorem same_table :
    (actual N h E P f e z q ht hs U T hm fee I hi).call = (matcher).body := rfl

include hi in
theorem short (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    GI.Tables.Compact H.degree ((matcher).body.run supply) :=
  ((matcher).exact supply (fun t _ => supply_good hf t)).2

end GI.LogSquared.Wide.Wire.LinearPlay
end
