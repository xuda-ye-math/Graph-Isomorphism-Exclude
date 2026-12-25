module

public import Isomorphism.LogSquared.LinearRAM.Budget
public import GITheory.Abelian.Types.Joint

@[expose] public section

/-! # Principal children with common kernel factors and unrounded charges -/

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

/-- The homogeneous count includes a probe whenever the suffix needs it.
The cost per scalar may be the real binary logarithm of the field size. -/
theorem principal_children (c₀ : ℝ) (hc : 0 ≤ c₀) :
    let z := Nat.card (q.task.Label H)
    let L := (marks q ha ht v ans).map Prod.fst
    L.countP GI.Vector.Affine.Frame.Types.Ticket.vector ≤ z^2 ∧
    L.countP GI.Vector.Affine.Frame.Types.Ticket.new ≤ 1 ∧
    L.countP GI.Vector.Affine.Frame.Types.Ticket.top ≤ 1 ∧
    (∀ a : q.task.Label H, z * (GI.Abelian.Types.degree a * c₀) ≤
      q.task.leaf.frame.dimension * c₀) ∧
    (∀ a b : q.task.Label H, GI.Abelian.Types.degree a = GI.Abelian.Types.degree b) ∧
    (∀ a b : q.task.Label H, Nonempty (GI.Abelian.Types.image a ≃* GI.Abelian.Types.image b)) ∧
    (∀ a : q.task.Label H, Nonempty ((GI.Abelian.Types.read a).ker ≃* GI.Abelian.Types.image a)) := by
  have h := count_requests q ha ht v ans
  exact ⟨h.homogeneous,h.preliminary,h.available,fun a => exact_mass q a c₀ hc,
    degree_eq q.task.leaf.simple,image_iso q.task.leaf.simple,fun a => kernel_iso a⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
