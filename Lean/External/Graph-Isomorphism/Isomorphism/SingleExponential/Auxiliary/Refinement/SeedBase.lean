module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Seed
public import Isomorphism.SingleExponential.Auxiliary.Linearization.BaseVisible

@[expose] public section

/-!
# Initializing the regular residue comparison
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

open Double.Site.Prepared

namespace Equation

variable (k : Equation) (r : k.Ready) {G : Type} [Group G] (E B : Family k.F G r.1)
    (a : IndexedBasis k.F (E.map (k.reduction r)).coeff)
    (b : IndexedBasis k.F (B.map (k.reduction r)).coeff)
    (label : k.G × k.H → G)
    (le : ∀ i p, E.allows (label i) p ↔ (k.leftFamily r).allows i.1 p)
    (lb : ∀ i p, B.allows (label i) p ↔ (k.rightFamily r).allows i.2 p)

def baseSeed : Seed k r G :=
  Seed.fromState k r (RegularModel.state k r E B a b) (k.residueFinite r) (k.residueSimple r)
    (k.residueBound r) ((k.residueBound r).trans (Nat.le_self_pow (by decide) _)) (k.residueBound r)
    (k.fromResidue r label E B le lb)

end Equation

namespace RecordView

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {G : α → Type} [∀ i, Group (G i)] (q : ∀ i, List (G i))
    (E B : ∀ i, Family (k i).F (G i) (r i).1)
    (a : ∀ i, IndexedBasis (k i).F ((E i).map ((k i).reduction (r i))).coeff)
    (b : ∀ i, IndexedBasis (k i).F ((B i).map ((k i).reduction (r i))).coeff)
variable (label : ∀ i, (k i).G × (k i).H → G i)
    (le : ∀ a i p, (E a).allows (label a i) p ↔ ((k a).leftFamily (r a)).allows i.1 p)
    (lb : ∀ a i p, (B a).allows (label a i) p ↔ ((k a).rightFamily (r a)).allows i.2 p)

theorem baseDisplay (fixed : RegularModel.fixed Γ k r)
    (data : RegularModel.current Γ k r q E B a b) :
    Seed.Display Γ q (fun i => (k i).baseSeed (r i) (E i) (B i)
      (a i) (b i) (label i) (le i) (lb i)) where
  base := fixed
  data := data
  expose := by
    intro ι Ω g inc u hu
    exact (h.weaken inc).fromResidue (fun i => label (g i)) (fun i => E (g i))
      (fun i => B (g i)) (fun i => le (g i)) (fun i => lb (g i)) u hu

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
