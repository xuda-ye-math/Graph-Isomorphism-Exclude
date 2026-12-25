module

public import Isomorphism.LogSquared.VectorRAM.Emission
public import Isomorphism.LogSquared.TerminalRAM.Index
public import GIReduce.Bound.LogSquared.TerminalEntry.Install

@[expose] public section

/-! # An index test selects the short transversal or the affine descent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open GI.Faithful.Ordinary.Frame.Quartic

abbrev reps (h : Host e) (v : VectorEntry.Child h.x.F e) (s : Core.Result (pairQuery v)) :=
  Threshold.representatives s.2.gens (VectorEntry.size h.x.j e)

abbrev quick (h : Host e) (v : VectorEntry.Child h.x.F e) (s : Core.Result (pairQuery v))
    (hn : reps h v s ≠ []) : Bits :=
  Jobs.vectorReply v.frame (Threshold.merge s.2.gens s.2.solvable_restriction v.pair hn).answer

def threshold (H : Test e) : Test e := fun a w t l y =>
  (∀ hz : reps a w t ≠ [], l = [] ∧ y = quick a w t hz) ∧
  (reps a w t = [] → H a w t l y)

def Down (H : Test e) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → WideEnd.Scene e),
    Host.Shown Γ (fun i => (x i).a) → WideEnd.Input Γ x →
    Num Γ (fun i => (x i).size) → (∀ i, (x i).reps = []) →
    ∀ (l : α → Script) (y : α → Bits),
    (∀ i, H (x i).a (x i).y (x i).leaf.core (l i) (y i)) → Plays Γ l y

theorem sizeWord {x : α → Host e} (h : Host.Shown Γ x) :
    Num Γ (fun i => VectorEntry.size (x i).x.j e) :=
  Cap.fixed_power (Cap.fixed_power (Cap.fixed_power
    ((h.degree.add (Num.const Γ 2)).mul h.measure) (Track.Child.sizePower e)) 10) 39

theorem given {x : α → Host e} (h : Host.Shown Γ x)
    (u : ∀ i, Leaf (x i)) (hw : Word Γ (fun i => (u i).q.word))
    (hl : PermList Γ (fun i => (u i).gens)) :
    WideEnd.Input Γ (fun i => (⟨x i,u i⟩ : WideEnd.Scene e)) :=
  ⟨⟨fun i => (x i).x.hd,fun i => (u i).active,h.degree,h.scale,Jobs.Transport.Data.of_word hw⟩,hl⟩

end GI.LogSquared.Wide.Wire.Payload.Motion
end
