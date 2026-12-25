module

public import Isomorphism.LogSquared.FrameRAM.MarkBook

@[expose] public section

/-! # Discard frames using a site outside the current batch -/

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

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

namespace Book
variable {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    (x : ∀ i, (a i).axes.Frame) (hx : Word Γ (fun i => (b i).stamp (x i)))

include hx in
theorem Read.tags (h : Read Γ b) (B : ∀ i, Finset (a i).v.P.I)
    (hb : Mask Γ a l B) :
    Num Γ (fun i => bit (FrameTree.tags (A := (a i).axes) (x i) ⊆ B i)) := by
  let v := fun i => (b i).vec
  let f := fun i => (b i).dual
  obtain ⟨p,d⟩ := Roster.halves (v := v) (f := f) (x := x) hx
  have hv := Roster.listAll (v := v) (fun i => (x i).1) (fun i y => y.1 ∈ B i) p (by
    intro β Δ e inc y hy
    apply (hb inc (fun i => (b (e i)).pos (y i).1) (h.vector inc y hy)).congr
    intro i
    rw [Book.index])
  have hf := Roster.listAll (v := f) (fun i => (x i).2) (fun i y => y.1 ∈ B i) d (by
    intro β Δ e inc y hy
    apply (hb inc (fun i => (b (e i)).pos (y i).1) (h.form inc y hy)).congr
    intro i
    rw [Book.index])
  apply (bit_and hv hf).congr
  intro i
  apply congrArg bit
  apply propext
  simp [FrameTree.tags,Finset.subset_iff]
  constructor
  · rintro ⟨r,s⟩ j (⟨y,hy⟩ | ⟨y,hy⟩)
    · exact r ⟨j,y⟩ hy
    exact s ⟨j,y⟩ hy
  intro u
  exact ⟨fun y hy => u (Or.inl ⟨y.2,hy⟩),fun y hy => u (Or.inr ⟨y.2,hy⟩)⟩

end Book

end Node

end GI.LogSquared.FrameRAM
end
