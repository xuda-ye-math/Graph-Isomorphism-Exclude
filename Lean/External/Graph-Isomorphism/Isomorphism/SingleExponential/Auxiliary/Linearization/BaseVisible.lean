module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Base
public import Isomorphism.SingleExponential.Auxiliary.Layers.View
public import Isomorphism.SingleExponential.Auxiliary.Refinement.View

@[expose] public section

/-!
# Displaying the base comparison

The existing quotient view gives both ordered generator lists.
Its source and target are also the two initial residue offsets.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement
open RefinementRAM

namespace RegularModel

variable {α : Type} (Γ : Formula.Context α) (k : α → HistoryRAM.Equation)
    (r : ∀ i, (k i).Ready)

abbrev fixed := Static Γ (fun i => ground (k i) (r i))

abbrev current {G : α → Type} [∀ i, Group (G i)]
    (l : ∀ i, List (G i)) (E B : ∀ i, Family (k i).F (G i) (r i).1)
    (a : ∀ i, IndexedBasis (k i).F ((E i).map ((k i).reduction (r i))).coeff)
    (b : ∀ i, IndexedBasis (k i).F ((B i).map ((k i).reduction (r i))).coeff) :=
  let _ : ∀ i, Finite ((k i).residueRing (r i)) := fun i => (k i).residueFinite (r i)
  Current Γ l (fun i => state (k i) (r i) (E i) (B i) (a i) (b i))

theorem visible {G X : α → Type} [∀ i, Group (G i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (D : ∀ i, GI.Tables.Subset.Domain (X i)) (π : ∀ i, G i →* Equiv.Perm (X i))
    (inj : ∀ i, Function.Injective (π i)) (l : ∀ i, List (G i))
    (top : ∀ i, listGroup (l i) = ⊤)
    (E B : ∀ i, Family (k i).F (G i) (r i).1)
    (he : ∀ i, IsSemisimpleRing ((E i).map ((k i).reduction (r i))).coeff)
    (hb : ∀ i, IsSemisimpleRing ((B i).map ((k i).reduction (r i))).coeff)
    (a : ∀ i, IndexedBasis (k i).F ((E i).map ((k i).reduction (r i))).coeff)
    (b : ∀ i, IndexedBasis (k i).F ((B i).map ((k i).reduction (r i))).coeff)
    (h : Components.View Γ (fun i => comparison (k i) (r i) (D i) (π i) (inj i)
      (l i) (top i) (E i) (B i) (he i) (hb i) (a i) (b i))) :
    fixed Γ k r ∧ current Γ k r l E B a b := by
  let _ : ∀ i, Finite ((k i).residueRing (r i)) := fun i => (k i).residueFinite (r i)
  exact ⟨⟨h.algebra,h.algebra,h.space,Map.identity h.space.target,h.source⟩,
    ⟨h.first,h.second,h.target,h.pLifts,h.rLifts,h.source,h.target⟩⟩

end RegularModel

namespace AtRecord

variable {α : Type} {Γ : Formula.Context α} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Forest.Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r)
include h

theorem baseVisible :
    RegularModel.fixed Γ (fun i => (t i).equation) r ∧
    RegularModel.current Γ (fun i => (t i).equation) r (fun i => (w i).x.localList)
      (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
      (fun i => (t i).equation.leftImage (r i)) (fun i => (t i).equation.rightImage (r i)) :=
  RegularModel.visible Γ (fun i => (t i).equation) r
    (fun i => (w i).j.charged.D.letters)
    (fun i => (w i).j.charged.π.comp (w i).x.K.subtype)
    (fun i => (w i).j.charged.D.inj.comp (w i).x.K.subtype_injective)
    (fun i => (w i).x.localList) (fun i => (w i).x.local_top)
    (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
    (fun i => (t i).equation.imageLeft (r i)) (fun i => (t i).equation.imageRight (r i))
    (fun i => (t i).equation.leftImage (r i)) (fun i => (t i).equation.rightImage (r i))
    h.residueView

theorem baseStatic :
    RegularModel.fixed Γ (fun i => (t i).equation) r := h.baseVisible.1

theorem baseCurrent :
    RegularModel.current Γ (fun i => (t i).equation) r (fun i => (w i).x.localList)
      (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
      (fun i => (t i).equation.leftImage (r i)) (fun i => (t i).equation.rightImage (r i)) :=
  h.baseVisible.2

end AtRecord

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
