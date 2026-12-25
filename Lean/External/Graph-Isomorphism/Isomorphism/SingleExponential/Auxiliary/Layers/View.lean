module

public import Isomorphism.SingleExponential.Auxiliary.Layers.BaseData
public import Isomorphism.SingleExponential.Auxiliary.Layers.Residue
public import Isomorphism.SingleExponential.Auxiliary.Components.View

@[expose] public section

/-!
# The physical first-quotient comparison

The ambient space is the full regular module. Its inclusion columns
are the basis itself. The input matrices are restored in label order
even when equal labels have several projective representatives.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace RecordView

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

theorem whole : Map Γ (fun i => (Double.Site.Prepared.RegularModel.fullBasis (k i) (r i)).2)
    (fun i => ((k i).residueBasis (r i)).2)
    (fun i => (⊤ : Submodule (k i).F ((k i).residueRing (r i))).subtype) := by
  have s := h.residue.target
  refine ⟨⟨s.prime,s.size⟩,s,s.basis.congr ?_⟩
  intro i
  rw [columns_eq]
  rfl

theorem residueOne : Word Γ (fun i => vector ((k i).residueBasis (r i)).2 1) :=
  h.semisimple.one

end RecordView
end GI.RAM.Auxiliary.SingleExponential.HistoryRAM

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open BasisRAM
variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

theorem AtRecord.residueView (h : AtRecord f Γ w d t r) :
    Components.View Γ (fun i => ((t i).residuePart (r i)).q) := by
  have b := h.recordView
  refine ⟨b.semisimple,b.whole,b.firstImage,b.secondImage,b.residueOne,
    b.residueTarget,b.residueLeft.congr ?_,b.residueRight.congr ?_⟩
  · intro i
    have he : (t i).equation.f.gens = (w i).x.localList.map (t i).pickedLeft :=
      (t i).listed_left.symm
    erw [he,List.map_map]
    rfl
  · intro i
    have he : (t i).equation.g.gens = (w i).x.localList.map (t i).pickedRight :=
      (t i).listed_right.symm
    erw [he,List.map_map]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
