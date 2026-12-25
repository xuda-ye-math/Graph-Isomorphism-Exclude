module

public import Isomorphism.LogSquared.LinearRAM.Principal

@[expose] public section

/-! # A semantic delivery on the marked trace with no new input field -/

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

open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable {d : ℕ} {g : Internal d} {H : Frame g} {hd : 5 ≤ d}
    (q : Item H hd) (ha : ¬ q.task.topOnly H) (ht : H.Exact)
    (v : q.task.leaf.frame.V)

def Tables (p : Sweep.Port) (ans : q.task.MarkedService H q.inside ha)
    (script : q.task.Mark H q.inside ha → Script) : Prop :=
  ∀ I : q.task.LinearTable H, q.task.Permitted H ht I →
    let R := q.task.orbitNumbered H ht
    Exchange p H.degree ((Codec.permutation H.degree).list.put (R.gens.map R.action))
      (I.packet R).encode (script (.table I,none)) (QuarticJoined.reply R (ans (.table I,none)))

structure Delivery (m : ℕ) (p : Sweep.Port) where
  ans : q.task.MarkedService H q.inside ha
  script : q.task.Mark H q.inside ha → Script
  children : Children m q ha ht ans script
  tables : Tables q ha ht p ans script
  valid : ∀ t ∈ marks q ha ht v ans, q.task.markGood H q.inside ha t (ans t)
  short : ∀ I, GI.Tables.Compact H.degree (ans (.table I,none))

variable {m : ℕ} {p : Sweep.Port} {q ha ht v}
namespace Delivery
variable (D : Delivery q ha ht v m p)

abbrev program := q.task.runStamped H q.inside ha ht v
abbrev result := (program (q := q) (ha := ha) (ht := ht) (v := v)).run D.ans
abbrev trace := (marks q ha ht v D.ans).flatMap D.script

end Delivery

def Linear (m : ℕ) (p : Sweep.Port) (u : StageInput) (t : Item u.F u.hd)
    (x : t.task.leaf.frame.V) (_ : t.task.leaf.job.origin = some x) (a : t.Reply) (s : Script) : Prop :=
  ∃ (no : ¬ t.task.topOnly u.F) (D : Delivery t no u.ht x m p), a = D.result ∧ s = D.trace

end GI.LogSquared.Wide.Wire.LinearPlay
end
