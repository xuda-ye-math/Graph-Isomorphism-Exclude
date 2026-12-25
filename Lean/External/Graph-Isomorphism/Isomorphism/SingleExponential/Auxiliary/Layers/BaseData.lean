module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Quotient
public import Isomorphism.SingleExponential.Auxiliary.History.Residue
public import Isomorphism.SingleExponential.Auxiliary.History.Sections

@[expose] public section

/-!
# Reading the two coefficient images and the first quotient target

Applying the linear quotient map to the inclusion columns produces
exactly the rows used by Computed.image. All three maps use the same
quotient basis.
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

theorem firstImage : Map Γ (fun i => ((k i).leftImage (r i)).2)
    (fun i => ((k i).residueBasis (r i)).2)
    (fun i => (((k i).leftFamily (r i)).map ((k i).reduction (r i))).coeff.val.toLinearMap) :=
  h.residue.target.embedded
    (fun i => (((k i).leftFamily (r i)).map ((k i).reduction (r i))).coeff.toSubmodule)
    (fun i => Computed.imageRows ((k i).reduction (r i)) ((k i).firstBasis (r i)))
    (fun _ => Computed.image_span _ _)
    (h.first.thenMap h.residue).images

theorem secondImage : Map Γ (fun i => ((k i).rightImage (r i)).2)
    (fun i => ((k i).residueBasis (r i)).2)
    (fun i => (((k i).rightFamily (r i)).map ((k i).reduction (r i))).coeff.val.toLinearMap) :=
  h.residue.target.embedded
    (fun i => (((k i).rightFamily (r i)).map ((k i).reduction (r i))).coeff.toSubmodule)
    (fun i => Computed.imageRows ((k i).reduction (r i)) ((k i).secondBasis (r i)))
    (fun _ => Computed.image_span _ _)
    (h.second.thenMap h.residue).images

theorem residueTarget : Word Γ (fun i => vector ((k i).residueBasis (r i)).2
    ((k i).reduction (r i) ((k i).targetUnit (r i)).val)) :=
  h.residue.apply _ h.target

theorem leftLifts : Word Γ (fun i => matrix ((k i).current (r i))
    ((k i).f.gens.map fun g => (((k i).leftFamily (r i)).lift g).val)) := by
  let n := fun i => (k i).f.gens.length
  have c := h.liftFin n
  exact list_map h.left.count (c.liftLeft _ (c.atLeft.get Sigma.snd (Num.finIndex Γ n)))

theorem rightLifts : Word Γ (fun i => matrix ((k i).current (r i))
    ((k i).g.gens.map fun g => (((k i).rightFamily (r i)).lift g).val)) := by
  let n := fun i => (k i).g.gens.length
  have c := h.liftFin n
  exact list_map h.right.count (c.liftRight _ (c.atRight.get Sigma.snd (Num.finIndex Γ n)))

theorem residueLeft : Word Γ (fun i => matrix ((k i).residueBasis (r i)).2
    ((k i).f.gens.map fun g =>
      ((((k i).leftFamily (r i)).map ((k i).reduction (r i))).lift g).val)) := by
  apply (h.residue.pushRows _ h.leftLifts).congr
  intro i
  rw [List.map_map]
  rfl

theorem residueRight : Word Γ (fun i => matrix ((k i).residueBasis (r i)).2
    ((k i).g.gens.map fun g =>
      ((((k i).rightFamily (r i)).map ((k i).reduction (r i))).lift g).val)) := by
  apply (h.residue.pushRows _ h.rightLifts).congr
  intro i
  rw [List.map_map]
  rfl

end RecordView
end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
