module

public import Isomorphism.LogSquared.FrameRAM.CascadeCells

@[expose] public section

/-! # Reading just the requested cells in row-major order -/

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
open GI.Service Sheet GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Auxiliary.SingleExponential.Double
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y} {r : α → Root} {f : α → Policy}

variable {s : ∀ i, Cell (D i) (w i) → List Ticket} {g : ∀ i, Grid (D i) (w i)}
    (d : Display Γ (b := b) D) (h : CellsReady Γ f s g)
include d h

theorem line {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (y : ∀ i, (b (e i)).Mark) (hy : Word Δ (fun i => name (D (e i)) (y i))) :
    Stage Δ (fun i => dialogue (f (e i))
      ((List.finRange ((w (e i)).turns (D (e i)) (y i)).length).flatMap
        fun j => s (e i) ⟨y i,j⟩))
      (fun i => (g (e i)).matrix.line (y i)) := by
  let n := fun i => ((w (e i)).turns (D (e i)) (y i)).length
  have v := ((d.pull inc).traverse (fun i => w (e i)) y hy).1
  have hn : Num Δ n := Atom.Probe.count (l := fun i => (w (e i)).turns (D (e i)) (y i))
    (f := fun i => ⇑(b (e i)).repr) v
  apply recordFin (f ∘ e) (fun i j => (b (e i)).code ((g (e i)).matrix.answer (y i) j))
    (fun i j => s (e i) ⟨y i,j⟩) hn
  intro γ Ω t k
  have sub : Inclusion Γ Ω (e ∘ Sigma.fst ∘ t) :=
    ⟨k.port ∘ some ∘ inc.port,fun u z =>
      (k.value (some (inc.port u)) z).trans (inc.value u (t z).1)⟩
  exact h sub (fun i => ⟨y (t i).1,(t i).2⟩)
    ((hy.liftFin n).weaken k) ((Num.finIndex Δ n).weaken k)

theorem matrix :
    Stage Γ (fun i => dialogue (f i) ((Grid.places (D i) (w i)).flatMap (s i)))
      (fun i => values (D i) (w i) (g i)) := by
  let n := fun i => (roster (b := b i) (D i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  intro β Δ e sub
  refine (recordList (fun i => roster (b := b i) (D i))
    (fun i => (g i).matrix.line) f
    (fun i x => (List.finRange ((w i).turns (D i) x).length).flatMap (fun j => s i ⟨x,j⟩))
    d.list.count (line d h inc (fun z => (roster (b := b z.1) (D z.1)).get z.2) d.list.entries) sub).congr ?_ (fun _ => rfl)
  intro i
  simp only [Function.comp_apply,Grid.places,List.flatMap_assoc,List.flatMap_map]
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
