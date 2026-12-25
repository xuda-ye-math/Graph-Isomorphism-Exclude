module

public import Isomorphism.LogSquared.FrameRAM.CascadeInline
public import Isomorphism.LogSquared.FrameRAM.ColumnLine
public import Isomorphism.LogSquared.FrameRAM.ColumnMatrix

@[expose] public section

/-! # Substitution of a definitionally constructed child -/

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

variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} (c : ∀ i, Sheet.Descent (x i))

theorem issueAt {a : α → Node} (e : ∀ i, (c i).child (p i) = a i)
    (f : α → Policy) (h : Bridge Γ r b p) (d : Data Γ a)
    (inj : ∀ i, Function.Injective (a i).coeffMap) (thin : ∀ i, (a i).Thin) :
    Issued Γ r b a f := by
  rw [← funext e] at d inj thin ⊢
  exact issue c f h d inj thin

theorem issueStack {u : α → Stacks.Call} (e : ∀ i, (c i).child (p i) = (u i).node)
    (f : α → Policy) (h : Bridge Γ r b p) (d : Data Γ (fun i => (u i).node)) :
    Issued Γ r b (fun i => (u i).node) f :=
  issueAt (a := fun i => (u i).node) c e f h d (fun i => (u i).detects)
    (fun i => Column.matrix (F := (u i).K) (V := Fin (u i).n → (u i).K) (u i).r)

theorem issueLine {u : α → Homogeneous.Call} (e : ∀ i, (c i).child (p i) = (u i).node)
    (f : α → Policy) (h : Bridge Γ r b p) (d : Data Γ (fun i => (u i).node)) :
    Issued Γ r b (fun i => (u i).node) f :=
  issueAt (a := fun i => (u i).node) c e f h d (fun i => (u i).faithful)
    (fun i => Column.line (u i))
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
