module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualSweep
public import Isomorphism.LogSquared.FrameRAM.CascadeInstall

@[expose] public section

/-! # One stored chart per question at a given level -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
structure Page where
  root : Root
  rate : Rate
  chart : Bits

namespace Page
variable (x : Page)

abbrev header := Driver.frame x.chart
abbrev shell := x.rate.stamp x.header
abbrev space := x.header.length + Cascade.room x.root

def admits (F : Page → Prop) (t : Ticket) : Prop :=
  ∃ x, F x ∧ ∃ s, Valid x.root s ∧ t = x.shell.stamp s

def control {F : Page → Prop} (h : F x) : Control where
  root := x.root
  x := x.rate
  header := x.header
  legal := admits F
  inside t ht := ⟨x,h,t,ht,rfl⟩

theorem size {s : Ticket} (v : Valid x.root s) : (x.shell.stamp s).arg.length ≤ x.space := by
  obtain ⟨a,j,p,h,pos,rfl⟩ := v
  rw [Shell.stamp,List.length_append]
  exact Nat.add_le_add_left
    ((j.wire_length x.root.L h.bounded pos x.root.size).trans (Nat.le_add_right _ _)) _

theorem output {s : Ticket} (v : Valid x.root s) {w : Bits} (hw : w ∈ s.post) :
    w.length ≤ x.space := by
  obtain ⟨a,j,p,h,pos,rfl⟩ := v
  exact (output_le x.root a j hw).trans (Nat.le_add_left _ _)

def initial := x.shell.stamp (ticket x.root x.root.a (Trail.start x.root.a))

theorem initialValid {F : Page → Prop} (h : F x)
    (b : Packet.Fits x.root.N x.root.a) (ok : x.root.Q x.root.a.profile)
    (pos : 0 < x.root.a.v.d) : admits F x.initial :=
  ⟨x,h,_,⟨x.root.a,Trail.start x.root.a,x.root.L.model,
    ⟨fun _ => HEq.rfl,b,ok,.first⟩,pos,rfl⟩,rfl⟩

end Page

variable {F : α → Page → Prop} {x : α → Page}
abbrev controls (x : α → Page) (h : ∀ i, F i (x i)) :=
  fun i => (x i).control (F := F i) (h i)

theorem initialWord (hv : Visible Γ (fun i => (x i).root))
    (hw : Word Γ (fun i => (x i).chart))
    (alg : Nonunit.Visible Γ (fun i => (x i).root.a.scalarBasis)) :
    Word Γ (fun i => (x i).initial.arg) :=
  (Fields.frame_word hw).append
    (Trail.save (firstMask hv.base) hv.base.entry.toData alg)

def Pages (Γ : Formula.Context α) (F : α → Page → Prop) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : β → Page, ∀ h : ∀ i, F (e i) (x i), Word Δ (fun i => (x i).chart) →
      Visible Δ (fun i => (x i).root) ∧ Boundary Δ (controls (F := F ∘ e) x h)
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
