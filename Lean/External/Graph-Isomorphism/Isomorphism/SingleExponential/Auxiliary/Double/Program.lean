module

public import Isomorphism.SingleExponential.Auxiliary.Double.ProbeStep
public import Isomorphism.SingleExponential.Auxiliary.Components.Branch

@[expose] public section

/-!
# Local instructions on a displayed restriction

A task includes the size comparison for every request it can make.
Its physical proof must handle any prefix of the corresponding reply
archive. The active site is reconstructed from the tagged frame and
its checked domain masks.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

variable {α β : Type} {Γ : Context α} {c : ℕ} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x}

abbrev Task (w : Site) (c : ℕ) := {s : w.Step c // w.Bounded s}

def terminal (w : Site) (r : w.x.Restriction) : w.Task c :=
  ⟨.terminal r,by
    intro f j hj
    exact False.elim (List.not_mem_nil hj)⟩

def Probe.task {w : Site} (p : w.Probe) : w.Task c := ⟨p.instruction c,p.bounded⟩

abbrev Handles (f : Components.entries.Steps c) (Γ : Context α) (w : α → Site)
    (a : ∀ i, (w i).Task c) :=
  Adaptive.HandlesInstruction (Components.entries.encoding f) Γ (fun i => (w i).parent)
    (fun i => (a i).val)

theorem handlesTerminal (f : Components.entries.Steps c) (r : ∀ i, (w i).x.Restriction)
    (hr : Word Γ (fun i => (w i).verdict (r i))) :
    Handles f Γ w (fun i => (w i).terminal (r i)) :=
  Adaptive.HandlesInstruction.terminal (Components.entries.encoding f) (fun i => (w i).parent) r
    (hr.congr fun i => (Components.entries.ordinary_verdict (w i) (r i)).symm)

structure Input (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (d : ∀ i, Displayed (w i).x) : Prop where
  frame : Adaptive.Visible (Components.entries.encoding f) Γ (fun i => (w i).parent)
  masks : Word Γ (fun i => Adaptive.DomainWire.encode (d i))
  site : Visible Γ w

theorem Input.reindex (v : Input f Γ w d) (e : β → α) :
    Input f (Γ.reindex e) (w ∘ e) (fun i => d (e i)) :=
  ⟨v.frame.reindex e,v.masks.reindex e,v.site.reindex e⟩

theorem Input.of_frame (j : α → Job) (x : ∀ i, Frame history (j i).charged)
    (a : ∀ i, Displayed (x i))
    (v : Adaptive.Visible (Components.entries.encoding f) Γ
      (fun i => Components.entries.ordinary (j i) (x i)))
    (m : Word Γ (fun i => Adaptive.DomainWire.encode (a i))) :
    Input f Γ (fun i => atFrame (j i) (x i) (a i)) a :=
  ⟨v,m,Visible.of_frame j x a
    ⟨v.degree,v.budget,(v.data.drop (Num.const _ 1)).congr fun _ => rfl⟩ v.generators v.tail⟩

abbrev Program (c : ℕ) := ∀ w : Site, Displayed w.x → w.Task c

namespace Program

variable (s : Program c)

def routine : Components.Routine c := fun j x a => (s (atFrame j x a) a).val

theorem preserves : s.routine.Preserves :=
  fun j x a _ hr => (s (atFrame j x a) a).property s.routine.steps hr

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : Components.entries.Steps c}, Input f Γ w d →
    Handles f Γ w (fun i => s (w i) (d i))

theorem physical (h : Renders s) : Physical s.routine.solver :=
  s.routine.physical s.preserves fun j x a v m => h (Input.of_frame j x a v m)

end Program
end GI.RAM.Auxiliary.SingleExponential.Double.Site
