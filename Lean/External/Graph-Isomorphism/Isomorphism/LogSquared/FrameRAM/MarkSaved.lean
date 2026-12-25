module

public import Isomorphism.LogSquared.FrameRAM.MarkLocate
public import Isomorphism.LogSquared.FrameRAM.MarkBranch

@[expose] public section

/-! # Store each ordered comparison exactly once at its row and column indices -/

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

variable {w : ∀ i, (b i).Hit} {M : ∀ i, Matrix (D i) (w i)}

def Matrix.line {s : Sheet} {u : List s.node.v.P.I} {d : s.node.Book u}
    {z : s.Hit} (m : Matrix d z) (x : s.Mark) :=
  book (List.finRange (z.turns d x).length) (fun j => s.code (m.answer x j))

abbrev Saved (Γ : Formula.Context α) {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    {D : ∀ i, (b i).node.Book (l i)} {w : ∀ i, (b i).Hit}
    (M : ∀ i, Matrix (D i) (w i)) :=
  Archive.Visible Γ (fun i => (M i).line) (fun i => roster (b := b i) (D i))

theorem readFin {n : α → ℕ} {f : ∀ i, Fin (n i) → Bits}
    (r : Archive.Visible Γ f (fun i => List.finRange (n i)))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i (j i)) := by
  apply (r.get (fun i => (j i).cast List.length_finRange.symm)
    (hj.congr fun _ => rfl)).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  rfl

theorem cell (h : Saved Γ M) (j : ∀ i, Fin (roster (b := b i) (D i)).length)
    (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, (w i).Column (D i) ((roster (b := b i) (D i)).get (j i)))
    (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (b i).code ((M i).answer _ (k i))) := by
  let x := fun i => (roster (b := b i) (D i)).get (j i)
  let n := fun i => ((w i).turns (D i) (x i)).length
  have r : Archive.Visible Γ (fun i u => (b i).code ((M i).answer (x i) u))
      (fun i => List.finRange (n i)) := h.get j hj
  exact readFin r k hk

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
