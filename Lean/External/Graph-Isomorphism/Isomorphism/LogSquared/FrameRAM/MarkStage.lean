module

public import Isomorphism.LogSquared.FrameRAM.MarkStore

@[expose] public section

/-! # Compute all ordered answers before exposing a single reusable table register -/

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

def Cells (Γ : Formula.Context α) {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    {D : ∀ i, (b i).node.Book (l i)} {w : ∀ i, (b i).Hit}
    (M : ∀ i, Matrix (D i) (w i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (b (e i)).Mark, Word Δ (fun i => name (D (e i)) (x i)) →
    ∀ j : ∀ i, (w (e i)).Column (D (e i)) (x i),
      Num Δ (fun i => (j i).val) →
      Word Δ (fun i => (b (e i)).code ((M (e i)).answer (x i) (j i)))

theorem Display.lineAt (h : Display Γ (b := b) D) (c : Cells Γ M)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (x : ∀ i, (b (e i)).Mark) (hx : Word Δ (fun i => name (D (e i)) (x i))) :
    Word Δ (fun i => (M (e i)).line (x i)) := by
  let n := fun i => ((w (e i)).turns (D (e i)) (x i)).length
  have step : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun u z => inc.value u z.1⟩
  exact Display.saveLine (b := fun i => b (e i)) (l := fun i => l (e i))
    (D := fun i => D (e i)) (w := fun i => w (e i)) (M := fun i => M (e i))
    (h.pull inc) x hx (c step (fun z => x z.1) (hx.liftFin n)
      (fun z => z.2) (Num.finIndex Δ n))

theorem Display.save (h : Display Γ (b := b) D) (c : Cells Γ M) : Saved Γ M := by
  let n := fun i => size (b i) (D i)
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact Archive.visible (f := fun i => (M i).line) (l := fun i => roster (b := b i) (D i))
    h.list.count (h.lineAt c inc (fun z => (roster (b := b z.1) (D z.1)).get z.2)
      h.list.entries)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
