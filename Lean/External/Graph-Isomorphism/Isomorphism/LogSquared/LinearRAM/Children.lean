module

public import Isomorphism.LogSquared.LinearRAM.Child

@[expose] public section

/-! # All three physical child channels are observed before the reply is clipped -/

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
    (ha : ¬ q.task.topOnly H) (hi : q.Inside (H.partSlice (some false)) H.leftover)
    (ht : H.Exact) (hs : Mixed.Source z.frame H)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10)
    (edge : q.task.LinearEdges H q.inside ha (Track.weight x.d l) z.frame)
    (inc : (GI.LogSquared.Wide.Principal.packets x.F l x.hd).Inclusion N.X)
local notation "portsAt" => ports q ha hi ht hs hg edge inc
local notation "addr" => address z q ha hi ht hs hg edge
local notation "portAt" => GI.LogSquared.Wide.Principal.send q ha hi ht hs hg edge inc
local notation "supply" => x.supply P f e
local notation "QueryAt" => GI.LogSquared.Wide.Principal.Question q ha

variable {n work calls : ℕ} (U : Focused.Early.Space x.F c w u n l)
    (T : Focused.TablesAt x.F c w u n work calls)
    (hm : (GI.Faithful.Ordinary.Matching.packet Available.extent).eval (Scales.mk x.d).P g.measure ≤ n)

local notation "current" => schedule go q ha main ht hs portsAt U T hm
local notation "logAt" => path N h E P f e z q ha ht hs portsAt U T hm

theorem children (yes : Matches N E inc) :
    Children x.j.measure q ha ht ((current).answer supply) logAt := by
  intro i
  refine ⟨replyAt N h P f e z (portAt i),?_,?_⟩
  · rw [← channel N h E P f e z q ha hi ht hs hg edge inc yes i]
    cases i with
    | compare | probe => rfl
    | preliminary b₀ y hy =>
      dsimp only [GI.LogSquared.Wide.Principal.Question.mark,path]
      unfold opening
      erw [dite_eq_left hy]
      rfl
  · cases i with
    | compare | probe =>
      simp only [Schedule.answer,Query.induced,Schedule.apply,schedule,
        GI.LogSquared.Wide.Principal.Question.mark,comparePart,probePart,Port.trim,
        Query.run_bind,Query.run,clip,replyAt]
      rfl
    | preliminary b₀ y hy =>
      dsimp only [Schedule.answer,Query.induced,Schedule.apply,schedule,
        GI.LogSquared.Wide.Principal.Question.mark]
      unfold preliminaryPart
      erw [dite_eq_left hy]
      simp only [Port.trim,Query.run_bind,Query.run,clip,replyAt]
      rfl

end GI.LogSquared.Wide.Wire.LinearPlay
end
