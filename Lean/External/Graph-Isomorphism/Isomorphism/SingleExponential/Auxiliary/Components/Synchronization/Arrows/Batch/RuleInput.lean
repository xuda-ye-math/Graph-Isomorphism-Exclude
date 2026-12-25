module

public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Batch.RuleJob
public import Isomorphism.SingleExponential.Auxiliary.Operators.Presented
public import Isomorphism.SingleExponential.Auxiliary.Double.Packet
public import Isomorphism.SingleExponential.Auxiliary.Basis.Unpack
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-!
# Prime-coordinate input for a unital operator rule
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

abbrev u (j : RuleJob) : j.G →* Perm (Fintype.card j.X) := j.job.u

theorem faithful (j : RuleJob) : Function.Injective j.u := j.job.faithful

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

structure Visible (Γ : Formula.Context α) (j : α → RuleJob) : Prop where
  field : Nonunit.Visible Γ (fun i => (j i).e)
  ring : Nonunit.Visible Γ (fun i => (j i).c)
  space : Shown Γ (fun i => (j i).b)
  inclusion : Map Γ (fun i => (j i).e) (fun i => (j i).c) (fun i => (j i).fieldMap)
  scalars : Map Γ (fun i => (j i).e) (fun i => rowEndBasis (j i).b) (fun i => (j i).scalars)
  left : Map Γ (fun i => (j i).b) (fun i => (j i).c)
    (fun i => (j i).P.left.restrictScalars (ZMod (j i).p))
  right : Map Γ (fun i => (j i).b) (fun i => (j i).c)
    (fun i => (j i).P.right.restrictScalars (ZMod (j i).p))
  point : Word Γ (fun i => vector (j i).b (j i).t)
  degree : Num Γ (fun i => Fintype.card (j i).X)
  labels : PermList Γ (fun i => (j i).l.map (j i).u)
  action : Word Γ (fun i => matrix (rowEndBasis (j i).b) ((j i).l.map (j i).action))

namespace Visible

variable {j : α → RuleJob} (h : Visible Γ j)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Visible Δ (fun i => j (e i)) :=
  ⟨h.field.weaken f,h.ring.weaken f,h.space.weaken f,h.inclusion.weaken f,h.scalars.weaken f,
    h.left.weaken f,h.right.weaken f,h.point.weaken f,h.degree.weaken f,Word.weaken h.labels f,
    h.action.weaken f⟩

theorem liftFin (d : α → ℕ) :
    Visible (Γ.bindFin d) (fun z => j z.1) := h.weaken ⟨some,fun _ _ => rfl⟩

theorem maps : Shown Γ (fun i => RuleBasis.maps (j i).b (j i).c) :=
  h.space.linear h.inclusion.target

theorem tests : Shown (V := fun i => (j i).K →ₗ[ZMod (j i).p] (j i).D →ₗ[ZMod (j i).p] (j i).C)
    Γ (fun i => RuleBasis.system (j i).e (j i).b (j i).c) :=
  h.inclusion.source.linear h.maps

end Visible

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob
