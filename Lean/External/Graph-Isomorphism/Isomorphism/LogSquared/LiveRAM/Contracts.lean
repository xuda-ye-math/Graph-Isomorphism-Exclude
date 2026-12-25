module

public import Isomorphism.LogSquared.CompactRAM.Installed

@[expose] public section

/-! # Transcript predicates for the three kinds of live residual request -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

abbrev Inside (u : StageInput) (q : Item u.F u.hd) :=
  q.Inside (u.F.partSlice (some false)) u.F.leftover

structure Contracts where
  top : ∀ (u : StageInput) (q : Item u.F u.hd) (r : Equations.Request q 0)
    (ho : q.task.topOnly u.F), (r.through u.ht ho).frame.Raw → Script → Prop
  linear : ∀ (u : StageInput) (q : Item u.F u.hd) (v : q.task.leaf.frame.V),
    q.task.leaf.job.origin = some v → q.Reply → Script → Prop
  perfect : ∀ (u : StageInput) (q : Item u.F u.hd), q.task.leaf.job.Seed →
    ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f → q.Reply → Script → Prop

namespace Contracts

variable (C : Contracts) (u : StageInput) (q : Item u.F u.hd) (r : Equations.Request q 0)

def active : q.Reply → Script → Prop :=
  match r.shape with
  | .linear v hv => C.linear u q v hv
  | .perfect z hn => C.perfect u q z hn

def result : Job.Link.Residual 0 := fun y t req ans s =>
  letI : Decidable (t.task.topOnly y.F) := Classical.propDecidable _
  Inside y t ∧
    if ho : t.task.topOnly y.F then
      ∃ a, ans = (req.through y.ht ho).pull a ∧ C.top y t req ho a s
    else C.active y t req ans s

end Contracts

end GI.LogSquared.Wide.Wire.LivePlay
end
