module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Initial
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Matched
public import Isomorphism.SingleExponential.Auxiliary.Linearization.State

@[expose] public section

/-!
# Observable initial data of the aligned layer

The target, offset and chosen generator matrices are all obtained
from the original record, with no new input at the higher level.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

private theorem change_left {F M V G H K : Type} [Field F] [Ring M] [Algebra F M]
    [Finite M] [Ring V] [Algebra F V] [Group G] [Group H] [Group K]
    {P : Family F G M} {R : Family F H M} {z : Mˣ} {π : M →ₐ[F] V}
    (o : P.Origin R z π) (E B : Family F K M)
    (e : E.coeff = P.coeff) (b : B.coeff = R.coeff) :
    (changeLabel o E B e b).left = o.left := rfl

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

variable (good : ∀ i, (k i).claim (r i) (j i+1)) (clear : ∀ i, (k i).Clear (r i) (j i))
    {G : α → Type} [∀ i, Group (G i)] (S : ∀ i, ((k i).stage (r i) (j i)).Lifts (G i))
variable (q : ∀ i, List (G i)) (a : ∀ i, G i → (k i).G × (k i).H)
    (left : ∀ i, (k i).f.gens = (q i).map fun g => (a i g).1)
    (right : ∀ i, (k i).g.gens = (q i).map fun g => (a i g).2)
    (lift : ∀ i g, (S i).choose g = (k i).motion (r i) (j i) (good i) (a i g))

variable (E B : ∀ i, Family (k i).F (G i) (r i).1)
    (e : ∀ i, (E i).coeff = ((k i).leftFamily (r i)).coeff)
    (b : ∀ i, (B i).coeff = ((k i).rightFamily (r i)).coeff)
    (valid : ∀ i a g, (E i).allows a (((k i).stage (r i) (j i)).P g) →
      (B i).allows a (((k i).stage (r i) (j i)).B g) → (S i).valid a g)

theorem originOffset :
    Word Γ (fun i => vector ((k i).residueBasis (r i)).2
      ((k i).reduction (r i)
        ((k i).layerOrigin (r i) (j i) (good i) (E i) (B i) (e i) (b i)).left.val)) := by
  apply (h.originResidue hj good).congr
  intro i
  exact congrArg (fun x : (r i).1ˣ =>
      vector ((k i).residueBasis (r i)).2 ((k i).reduction (r i) x.val))
    (change_left ((k i).originAt (r i) (j i) (good i)) (E i) (B i) (e i) (b i)).symm

include left right lift

theorem layerCurrent : Initial (L := fun i => (k i).stage (r i) (j i))
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) q S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i))
    (fun i => (k i).adjusted (r i) (j i) (good i)) clear
    (fun i => (k i).layerOrigin (r i) (j i) (good i) (E i) (B i) (e i) (b i)) e b
    (fun i => (k i).aligned (r i) (j i) (good i) (E i) (B i) (e i) (b i)) valid Γ :=
  LayerView.initial (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) q S
    (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i))
    (fun i => (k i).adjusted (r i) (j i) (good i)) clear
    (fun i => (k i).layerOrigin (r i) (j i) (good i) (E i) (B i) (e i) (b i)) e b
    (fun i => (k i).aligned (r i) (j i) (good i) (E i) (B i) (e i) (b i)) valid
    (h.layerView hj) (h.moved hj good) (h.originOffset hj good E B e b)
    (h.layerRows hj good clear S q a left right lift)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
