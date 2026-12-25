module

public import Isomorphism.LogSquared.FrameRAM.MarkShare

@[expose] public section

/-! # Reduce a single batch to a table of reachable ordered pairs only on successful alignments -/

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

variable {f : ∀ i, (b i).node.Meets}
    (main : CFSG) (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i)
    (P : ∀ i (z : (b i).Hit), Matrix (D i) z)

def screen {s : Sheet} {u : List s.node.v.P.I} (d : s.node.Book u)
    (meet : s.node.Meets) (n : ℕ) (bound : s.K.index ≤ n)
    (m : ∀ z : s.Hit, Matrix d z) :=
  s.run main (fun z => (m z).result meet n bound)

include hn in
theorem Display.screenWord (h : Display Γ (b := b) D)
    (meet : Intersections Γ (a := fun i => (b i).node) f)
    (program : ∀ (z : ∀ i : Live b, (b i.val).Hit),
      Display (Γ.reindex (sourceIndex b)) (b := b ∘ sourceIndex b) (fun i => D i.val) →
      Cells (Γ.reindex (sourceIndex b)) (b := b ∘ sourceIndex b)
        (D := fun i => D i.val) (w := z) (fun i => P i.val (z i))) :
    Word Γ (fun i => (b i).node.output
      (screen main (s := b i) (D i) (f i) (n i) (hi i) (P i)).answer) := by
  apply h.toRead.run main (fun i z => (P i z).result (f i) (n i) (hi i))
  intro z _
  let e := sourceIndex b
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have d := h.pull inc
  exact d.shared (w := z) (M := fun i => P i.val (z i)) (f := fun i => f i.val)
    (program z d) (Intersections.pull (a := fun i => (b i).node) (f := f) meet inc)
    (fun i => n i.val) (hn.weaken inc) (fun i => hi i.val)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
