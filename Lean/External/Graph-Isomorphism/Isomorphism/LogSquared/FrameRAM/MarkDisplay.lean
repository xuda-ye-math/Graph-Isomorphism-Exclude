module

public import Isomorphism.LogSquared.FrameRAM.MarkOrbit

@[expose] public section

/-! # Read frame and orbit data at a measured threshold -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

abbrev name {s : Sheet} {u : List s.node.v.P.I} (d : s.node.Book u) (x : s.Mark) :=
  d.stamp x.val

structure Display (Γ : Formula.Context α) {b : α → Sheet}
    {l : ∀ i, List (b i).node.v.P.I} (D : ∀ i, (b i).node.Book (l i)) : Prop
    extends Read Γ b where
  book : Book.Read Γ D
  list : Archive.Visible Γ (fun i => name (s := b i) (D i))
    (fun i => roster (b := b i) (D i))

theorem Read.display (h : Read Γ b) (d : Book.Read Γ D)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (scale : Scale Γ (fun i => (b i).node)) : Display Γ (b := b) D := by
  refine ⟨h,d,?_⟩
  obtain ⟨u,n,cap,room⟩ := d.frameBound scale
  exact d.scan (fun i => (b i).B) Test.familyCap u cap room mask

theorem Display.pull (h : Display Γ (b := b) D) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    Display Δ (b := b ∘ e) (fun i => D (e i)) :=
  ⟨h.toRead.pull inc,h.book.pull inc,h.list.pull e inc.port inc.value⟩

theorem Display.stop (h : Display Γ (b := b) D) (x : ∀ i, (b i).Mark)
    (hx : Word Γ (fun i => name (D i) (x i))) :
    RowScan.Test (fun i => (b i).repr) (fun i => (b i).stop (x i)) Γ := by
  intro β Δ e inc g hg
  apply (h.book.fixed inc (fun i => (x (e i)).val) (fun i => (g i).val)
    (hx.weaken inc) hg).congr
  intro i
  erw [← Batch.onRows_stabilizer (b (e i)).node.axes (b (e i)).B
    (b (e i)).node.z.t Test.familyCap (x (e i))]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
