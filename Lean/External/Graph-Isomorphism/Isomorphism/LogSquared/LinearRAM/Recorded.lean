module

public import Isomorphism.LogSquared.LinearRAM.Routes

@[expose] public section

/-! # The four marked requests produce exactly the required wire records -/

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

theorem guard_record (ok : Retains N h z extra q ha A)
    (b₀ : GI.Tables.Answer (q.task.Γ H)) (y : q.task.PrincipalRequest H q.inside ha) :
    record (preliminaryPart (work := work) (calls := calls) go q ha ht A b₀ y)
      (opening N h E P f e z q ha A b₀ y) := by
  unfold preliminaryPart opening
  by_cases hy : q.task.LinearFits H q.inside ha y
  · erw [dite_eq_left hy,dite_eq_left hy]
    exact trimmed N h E P f e z extra _ _ _ (ok.preliminary b₀ y hy)
  · erw [dite_eq_right hy,dite_eq_right hy]
    constructor
    · intro _ hv
      cases hv
    · exact Local.Record.nil

theorem logged (ok : Retains N h z extra q ha A) (t : q.task.Mark H q.inside ha) :
    record ((plan).part t) (scriptAt t) := by
  rcases t with ⟨t,b₀⟩
  cases t with
  | compare a s t =>
    dsimp only [schedule,path,comparePart]
    exact trimmed N h E P f e z extra _ _ _ (ok.compare a s t)
  | probe a =>
    dsimp only [schedule,path,probePart]
    exact trimmed N h E P f e z extra _ _ _ (ok.probe a)
  | table I =>
    dsimp only [schedule,path]
    apply terminal
    rfl
  | preliminary y =>
    exact guard_record N h E P f e z extra q ha ht A ok b₀ y

theorem records (ok : Retains N h z extra q ha A) {Y : Type}
    (p : Query (q.task.MarkReply H q.inside ha) Y) :
    Records N h E P f e z extra plan p scriptAt :=
  fun t _ => logged N h E P f e z extra q ha ht hs A U T hm ok t

end GI.LogSquared.Wide.Wire.LinearPlay
end
