module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Matrices
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Ground

@[expose] public section

/-!
# Matched matrices from the stored record

Apply the original two correction passes to each aligned input
label. Read its motion, residue and translation on the same list.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

variable (good : ∀ i, (k i).claim (r i) (j i+1)) (clear : ∀ i, (k i).Clear (r i) (j i))
    {G : α → Type} [∀ i, Group (G i)] (S : ∀ i, ((k i).stage (r i) (j i)).Lifts (G i))

theorem chosen (g : ∀ i, G i) (a : ∀ i, (k i).G × (k i).H)
    (ha : Word Γ (fun i => vector (k i).left.op ((k i).A.action (a i).1).val))
    (hb : Word Γ (fun i => vector (k i).right.op ((k i).B.action (a i).2).val))
    (lift : ∀ i, (S i).choose (g i) = (k i).motion (r i) (j i) (good i) (a i)) :
    At (L := fun i => (k i).stage (r i) (j i))
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i)) g Γ :=
  LayerView.atLabel (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i)) (h.layerView hj) g
    (fun i => (k i).motion (r i) (j i) (good i) (a i)) lift
    (h.act hj good a ha hb) (h.image hj good a ha hb) (h.shift hj good a ha hb)

variable (q : ∀ i, List (G i)) (a : ∀ i, G i → (k i).G × (k i).H)
    (left : ∀ i, (k i).f.gens = (q i).map fun g => (a i g).1)
    (right : ∀ i, (k i).g.gens = (q i).map fun g => (a i g).2)
    (lift : ∀ i g, (S i).choose g = (k i).motion (r i) (j i) (good i) (a i g))
include left right lift

theorem layerRows : Matrices (L := fun i => (k i).stage (r i) (j i))
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) q S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i)) Γ := by
  let d := fun i => (q i).length
  have view := h.liftFin d
  let p := fun z : Σ i, Fin (d i) => a z.1 ((q z.1).get z.2)
  have l := h.selected_left q a left
  have m := h.selected_right q a right
  have row := view.chosen (hj.liftFin d) (fun z => good z.1) (fun z => clear z.1)
    (fun z => S z.1) (fun z => (q z.1).get z.2) p l m
    (fun z => lift z.1 ((q z.1).get z.2))
  exact list_matrices (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) q S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i)) (h.selected_count q a left)
    row

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
