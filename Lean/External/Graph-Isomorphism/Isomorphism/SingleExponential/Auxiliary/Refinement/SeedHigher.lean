module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Package

@[expose] public section

/-!
# Initializing a higher comparison directly from the equation
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ) (h : k.claim r (j+1)) (clear : k.Clear r j)
    {G : Type} [Group G] (S : (k.stage r j).Lifts G)
    (E B : Family k.F G r.1) (e : E.coeff = (k.leftFamily r).coeff)
    (b : B.coeff = (k.rightFamily r).coeff)
    (valid : ∀ a g, E.allows a ((k.stage r j).P g) → B.allows a ((k.stage r j).B g) → S.valid a g)
    (label : k.G × k.H → G)
    (le : ∀ i p, E.allows (label i) p ↔ (k.leftFamily r).allows i.1 p)
    (lb : ∀ i p, B.allows (label i) p ↔ (k.rightFamily r).allows i.2 p)

abbrev higherSeed : Seed k r G :=
  k.withMatrices r (L := k.stage r j) (k.sectionAt r j) (k.baseBasis r j)
    (k.layerBasis r j) (k.residueBasis r) S (k.shiftAt r j) (@shifted k r j clear)
    (k.adjusted r j h) clear E B (k.targetUnit r) (k.layerOrigin r j h E B e b)
    e b (k.aligned r j h E B e b) valid (k.residueFinite r) (k.residueSimple r)
    (k.fromResidue r label E B le lb) (k.ground_size r j clear)
    (k.ground_room r j clear) (k.residueBound r)

end Equation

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
variable (label : ∀ i, (k i).G × (k i).H → G i)
    (le : ∀ a i p, (E a).allows (label a i) p ↔ ((k a).leftFamily (r a)).allows i.1 p)
    (lb : ∀ a i p, (B a).allows (label a i) p ↔ ((k a).rightFamily (r a)).allows i.2 p)
include left right lift

theorem higherDisplay :
    Seed.Display Γ q (fun i => (k i).higherSeed (r i) (j i) (good i) (clear i)
      (S i) (E i) (B i) (e i) (b i) (valid i) (label i) (le i) (lb i)) := by
  unfold Equation.higherSeed
  refine @displayMatrices α Γ k r G _ (fun i => ↥(r i).1) _ _ _
    (fun i => (k i).stage (r i) (j i))
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => (k i).baseBasis (r i) (j i)) (fun i => (k i).layerBasis (r i) (j i))
    (fun i => (k i).residueBasis (r i)) q S (fun i => (k i).shiftAt (r i) (j i))
    (fun i => @Equation.shifted (k i) (r i) (j i) (clear i))
    (fun i => (k i).adjusted (r i) (j i) (good i)) clear E B (fun i => (k i).targetUnit (r i))
    (fun i => (k i).layerOrigin (r i) (j i) (good i) (E i) (B i) (e i) (b i)) e b
    (fun i => (k i).aligned (r i) (j i) (good i) (E i) (B i) (e i) (b i)) valid
    (fun i => (k i).residueFinite (r i)) (fun i => (k i).residueSimple (r i))
    (fun i => (k i).fromResidue (r i) (label i) (E i) (B i) (le i) (lb i))
    (fun i => (k i).ground_size (r i) (j i) (clear i))
    (fun i => (k i).ground_room (r i) (j i) (clear i)) (fun i => (k i).residueBound (r i))
    (h.layerView hj) (h.negative hj) (h.layerCurrent hj good clear S q a left right lift E B e b valid)
    (fun {_ _ g} inc u hu => (h.weaken inc).fromResidue (fun i => label (g i))
      (fun i => E (g i)) (fun i => B (g i)) (fun i => le (g i)) (fun i => lb (g i)) u hu)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
