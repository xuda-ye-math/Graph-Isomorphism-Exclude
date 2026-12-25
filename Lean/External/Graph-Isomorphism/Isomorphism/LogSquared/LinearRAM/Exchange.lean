module

public import Isomorphism.LogSquared.LinearRAM.Match

@[expose] public section

/-! # No new event or change of answer from clipping a valid head table -/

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

include hi

theorem traced (b₀ : GI.Tables.Answer (q.task.Γ H)) :
    scriptAt (.table I,b₀) =
      (office).log (actual N h E P f e z q ht hs U T hm fee I hi).call := by
  rw [same_table]
  simp only [path,outside,tablePart,Fragment.terminal,table,dite_eq_left hi,
    events,Query.requests_bind,Query.requests,List.append_nil]
  rfl

theorem unclipped (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (b₀ : GI.Tables.Answer (q.task.Γ H)) :
    (plan).answer supply (.table I,b₀) = (matcher).body.run supply := by
  simp only [Schedule.answer,Query.induced,Schedule.apply,schedule,tablePart,
    Fragment.terminal,table,dite_eq_left hi,Query.run_bind,Query.run]
  exact Linked.Input.clip_eq _ (short (x := x) (main := main) P f e z q ht hs U T hm I hi hf)

theorem exchange (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (b₀ : GI.Tables.Answer (q.task.Γ H)) :
    Exchange office H.degree ((Codec.permutation H.degree).list.put
      ((num).gens.map (num).action)) (I.packet num).encode
      (scriptAt (.table I,b₀)) (QuarticJoined.reply num ((plan).answer supply (.table I,b₀))) := by
  refine ⟨actual N h E P f e z q ht hs U T hm fee I hi,rfl,rfl,rfl,
    traced N h E P f e z q ha ht hs A U T hm fee I hi b₀,?_⟩
  rw [unclipped N h P f e z q ha ht hs A U T hm I hi hf]
  rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
