module

public import Isomorphism.LogSquared.RecoveryRAM.Scale

@[expose] public section

/-! # A bit-level contract independent of the hidden affine carrier -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

structure Desk (Γ : Formula.Context α) (port : α → Sweep.Port) : Prop where
  degree : Num Γ (fun i => (port i).d)
  scale : Num Γ (fun i => (Scales.mk (port i).d).P)
  saved : Word Γ (fun i => (port i).j.payload.encode)
  valid : ∀ i q, Wide.valid q ((port i).f q)
  tables : Sweep.TablesPlay Γ port

def Receipt (main : GI.CFSG) (side : Side) (e : ℕ) (p : Sweep.Port)
    (w : Bits) (s : Script) (v : Bits) : Prop :=
  ∃ (z : ProjectedPlay.Route) (a : Link z), z.port = p ∧ z.e = e ∧ Attached side z a ∧
    Affine.packet z.T.action z.x = w ∧ z.port.log (z.solve main) = s ∧
    z.reply (z.port.output (z.solve main)) = v

namespace Desk
variable {p : α → Sweep.Port} (h : Desk Γ p)
include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (inc : Inclusion Γ Δ e) :
    Desk Δ (fun i => p (e i)) :=
  ⟨h.degree.pull e inc.port inc.value,h.scale.pull e inc.port inc.value,
    h.saved.pull e inc.port inc.value,fun i => h.valid (e i),Sweep.TablesPlay.pull (Γ := Γ) (x := p) h.tables e inc⟩

theorem start (e : ℕ) (z : α → ProjectedPlay.Route)
    (hp : ∀ i, (z i).port = p i) (he : ∀ i, (z i).e = e)
    (hw : Word Γ (fun i => Affine.packet (z i).T.action (z i).x)) :
    Start Γ z := by
  have k : Desk Γ (fun i => (z i).port) := (funext hp).symm ▸ h
  exact ⟨Affine.Data.read hw,k.degree,k.scale,
    (rows (j := fun i => (z i).port.j) e k.degree k.saved).congr
      (fun i => congrArg (Equations.rowsBound (z i).port.j) (he i).symm),k.valid,k.tables⟩

end Desk

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
