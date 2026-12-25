module

public import Isomorphism.LogSquared.FrameRAM.MarkSaved

@[expose] public section

/-! # Read the successful ordered comparison or its failure from the saved matrix -/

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

open Coupling
variable {F : ∀ i, ∀ p : Pair (b i).group, p.Reply}

abbrev size (b : Sheet) {s : List b.node.v.P.I} (d : b.node.Book s) :=
  (roster (b := b) d).length

theorem pullSaved (r : Saved Γ M) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Saved Δ (b := fun i => b (e i)) (l := fun i => l (e i))
      (D := fun i => D (e i)) (w := fun i => w (e i)) (fun i => M (e i)) :=
  Archive.Visible.pull (f := fun i => (M i).line)
    (l := fun i => roster (b := b i) (D i)) r e inc.port inc.value

theorem Display.entry (h : Display Γ (b := b) D) (r : Saved Γ M)
    (j : ∀ i, Fin (size (b i) (D i))) (hj : Num Γ (fun i => (j i).val))
    (t : ∀ i, (b i).group) (ht : Scan.Table Γ (fun i => (b i).repr (t i))) :
    Word Γ (fun i => (b i).code ((M i).entry ((roster (b := b i) (D i)).get (j i)) (t i))) := by
  let x := fun i => (roster (b := b i) (D i)).get (j i)
  exact cell r j hj (fun i => (w i).locate (D i) (x i) (t i))
    (h.locate w x (h.list.get j hj) t ht)

theorem Display.entryOn (h : Display Γ (b := b) D) (r : Saved Γ M)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Fin (size (b (e i)) (D (e i)))) (hj : Num Δ (fun i => (j i).val))
    (t : ∀ i, (b (e i)).group) (ht : Scan.Table Δ (fun i => (b (e i)).repr (t i))) :
    Word Δ (fun i => (b (e i)).code ((M (e i)).entry
      ((roster (b := b (e i)) (D (e i))).get (j i)) (t i))) :=
  Display.entry (b := fun i => b (e i)) (l := fun i => l (e i))
    (D := fun i => D (e i)) (w := fun i => w (e i)) (M := fun i => M (e i))
    (h.pull inc) (pullSaved r inc) j hj t ht

theorem Display.column (h : Display Γ (b := b) D) (r : Saved Γ M)
    (t : ∀ i, (b i).group) (ht : Scan.Table Γ (fun i => (b i).repr (t i))) :
    Word (Γ.bindFin (fun i => size (b i) (D i))) (fun z => (b z.1).code
      ((M z.1).entry ((roster (b := b z.1) (D z.1)).get z.2) (t z.1))) := by
  let n := fun i => size (b i) (D i)
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.entryOn r inc (fun z => z.2) (Num.finIndex Γ n) (fun z => t z.1) (ht.liftFin n)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
