module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualDriver
public import Isomorphism.LogSquared.FrameRAM.LocalLeaf

@[expose] public section

/-! # Inherited inventories on charged pages -/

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
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}


abbrev stock (g : α → Control) (a : α → Node) :=
  ∀ i, Local.Inventory (a i).profile (g i).x.r (g i).x.W (g i).x.u

structure Exhibit (Γ : Formula.Context α) (g : α → Control)
    (t : stock g (fun i => (g i).root.a)) : Prop where
  root : Visible Γ (roots g)
  header : Word Γ (fun i => (g i).header)
  funds : Local.Allowance Γ (fun i => (g i).x.r) (fun i => (g i).x.W)
  access : Local.Loaded Γ (v := fun i => (g i).root.a)
    (fun i => (g i).root.L.order) (fun i => (g i).root.L.model) t
  price : ∀ i, (t i).bitCost = (g i).x.passive

structure Retained (Γ : Formula.Context α) (g : α → Control) (a : α → Node)
    (j : ∀ i, Trail (g i).root.a (a i)) (p : ∀ i, (a i).Model)
    (d : stock g a) : Prop extends Prepared Γ (roots g) a j p where
  funds : Local.Allowance Γ (fun i => (g i).x.r) (fun i => (g i).x.W)
  access : Local.Loaded Γ (v := a) (orders (r := roots g) j) p d
  price : ∀ i, (d i).bitCost = (g i).x.passive

namespace Exhibit
variable {t : stock g (fun i => (g i).root.a)} (h : Exhibit Γ g t)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Exhibit Δ (g ∘ e) (fun i => t (e i)) :=
  ⟨h.root.pull inc,h.header.weaken inc,h.funds.pull inc,h.access.pull inc,fun i => h.price (e i)⟩

theorem retain (w : Prepared Γ (roots g) a j p) : ∃ d : stock g a, Retained Γ g a j p d := by
  choose d k using fun i => Local.inheritInventory (t i) (w.fits i).history
  exact ⟨d,w,h.funds,h.access.restore w.indexed (fun i => (w.fits i).aligned) k,
    fun i => (k i).cost.symm.trans (h.price i)⟩

end Exhibit
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
