module

public import Isomorphism.LogSquared.LinearRAM.Exchange

@[expose] public section

/-! # Principal children on the actual marked trace, including the kernel probe -/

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

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
attribute [local instance] Task.finiteImage
variable {d : ℕ} {g : Internal d} {H : Frame g} {hd : 5 ≤ d} (q : Item H hd)
    (ha : ¬ q.task.topOnly H) (ht : H.Exact) (v : q.task.leaf.frame.V)
    (ans : q.task.MarkedService H q.inside ha)

abbrev marks := (q.task.runStamped H q.inside ha ht v).requests ans

theorem unmark :
    (marks q ha ht v ans).map Prod.fst =
    (q.task.runLinear H q.inside ha ht v).requests (q.task.readMarked H q.inside ha ans) := by
  rw [marks,q.task.stamped_trace,List.map_map]
  exact List.map_id _

theorem count_requests :
    GI.Vector.Affine.Frame.Types.Ticket.Budget
      ((marks q ha ht v ans).map Prod.fst) (Nat.card (q.task.Label H) ^ 2) := by
  rw [unmark]
  exact q.task.linear_budget H q.inside ha ht v _

theorem dimension (a : q.task.Label H) :
    Nat.card (q.task.Label H) * GI.Abelian.Types.degree a ≤ q.task.leaf.frame.dimension := by
  rw [← q.task.type_count H]
  exact row_mass q.task.leaf.frame (q.task.gamma H) q.task.leaf.simple q.task.leaf.positive a

theorem exact_mass (a : q.task.Label H) (c : ℝ) (hc : 0 ≤ c) :
    (Nat.card (q.task.Label H) : ℝ) * (GI.Abelian.Types.degree a * c) ≤
      q.task.leaf.frame.dimension * c := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast dimension q a) hc

end GI.LogSquared.Wide.Wire.LinearPlay
end
