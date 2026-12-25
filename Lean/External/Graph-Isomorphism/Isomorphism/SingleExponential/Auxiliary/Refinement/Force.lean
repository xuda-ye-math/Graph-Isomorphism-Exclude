module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Original
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Test
public import Isomorphism.SingleExponential.Auxiliary.Layers.Cut

@[expose] public section

/-!
# Converting a translated ideal into a strict descent

An exact pair projects to an original residue at the common label.
Its membership in the translated ideal is therefore necessary
independently of the sequence of side restrictions.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

namespace Equation

variable (k : Equation) (r : k.Ready)
    {G : Type} [Group G] (label : k.G × k.H → G)
    (E B : Family k.F G r.1)
    (e : ∀ i p, E.allows (label i) p ↔ (k.leftFamily r).allows i.1 p)
    (b : ∀ i p, B.allows (label i) p ↔ (k.rightFamily r).allows i.2 p)

def fromResidue (u : Cut k.F (original E B (k.targetUnit r))) :
    k.Obstacle (k.asCurrent r) where
  W := k.residueRing r
  π := k.reduction r
  onto := bar_surjective
  b := k.residueBasis r
  l := u.rows
  s := u.target
  proper := u.proper
  necessary := by
    intro i j p q hi hj hp hq he
    obtain ⟨hx,hy,eq⟩ := r.2.val.pair k.d hi hj hp hq he
    exact u.forces _ ⟨label (i,j),_,_,(e _ _).mpr hx,(b _ _).mpr hy,eq,rfl⟩

end Equation

namespace RecordView

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

theorem fromResidue {G : α → Type} [∀ i, Group (G i)]
    (label : ∀ a, (k a).G × (k a).H → G a)
    (E B : ∀ a, Family (k a).F (G a) (r a).1)
    (e : ∀ a i p, (E a).allows (label a i) p ↔ ((k a).leftFamily (r a)).allows i.1 p)
    (b : ∀ a i p, (B a).allows (label a i) p ↔ ((k a).rightFamily (r a)).allows i.2 p)
    (u : ∀ a, Cut (k a).F (original (E a) (B a) ((k a).targetUnit (r a))))
    (hu : RefinementRAM.Rows Γ (fun i => (k i).residueBasis (r i)) u) :
    Exposed Γ k (fun i => (k i).asCurrent (r i))
      (fun i => (k i).fromResidue (r i) (label i) (E i) (B i) (e i) (b i) (u i)) :=
  ⟨h.residue,hu.first,hu.second⟩

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
