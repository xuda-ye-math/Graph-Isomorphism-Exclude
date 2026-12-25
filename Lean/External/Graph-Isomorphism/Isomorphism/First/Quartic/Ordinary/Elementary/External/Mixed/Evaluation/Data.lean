module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Columns

@[expose] public section

/-!
# Encoding evaluations and the coefficient action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell

namespace Cell

variable (x : Cell)

abbrev word (w : x.U) := Elimination.row (Coordinates.fromBasis x.tests).tests w

end Cell

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Dimensions

variable (d : Dimensions Γ x)
include d


theorem entryAt (v : ∀ i, (x i).V) (hv : CoordinatesAt Γ x v)
    (j : ∀ i, Fin (x i).count) (hj : Num Γ (fun i => (j i).val)) :
    Coeff Γ (fun i => (x i).tests.repr ((x i).vector (v i)) (j i)) := by
  obtain ⟨ho,hs⟩ := d.split j hj
  obtain ⟨ha,hb⟩ := d.pair (fun i => (j i).divNat) ho
  obtain ⟨hc,he,hf⟩ := d.triple (fun i => (j i).modNat) hs
  let z := fun i => (x i).e (j i).modNat.divNat
  let w := fun i => (x i).D.basis.repr (v i) (j i).modNat.modNat.modNat
  have a := d.fieldData.entry (fun i => (j i).modNat.divNat) hc
  have b := d.read v hv (fun i => (j i).modNat.modNat.modNat) hf
  have c := field (x := x) (fun i => z i * w i) (d.fieldData.mul z w a b)
    (fun i => (j i).divNat.divNat) ha
  exact (Coeff.iteEq he hb c (Coeff.zero _ _)).congr
    fun i => ((x i).coordinate_test (v i) (j i)).symm

theorem vector (v : ∀ i, (x i).V) (hv : CoordinatesAt Γ x v) :
    Word Γ (fun i => (x i).word ((x i).vector (v i))) := by
  let n := fun i => (x i).count
  exact pack_residues (k := n) (p := fun i => (x i).p) (V := fun i => (x i).U)
    (fun i => (x i).tests) (fun i => (x i).vector (v i)) d.count
    ((d.liftFin n).entryAt (fun z => v z.1) (hv.liftFin n) Sigma.snd (Num.finIndex Γ n))

set_option maxRecDepth 4000 in
theorem coefficient (r : ∀ i, Fin ((x i).width * (x i).width)) (s : ∀ i, Fin (x i).count)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (x i).job.row ((x i).job.coefficient (r i) (s i))) := by
  obtain ⟨ha,hb⟩ := RestoreRAM.indices (m := fun i => (x i).width) d.width r hr
  obtain ⟨hc,he⟩ := d.split s hs
  let j := fun i => finProdFinEquiv ((r i).divNat,(s i).modNat)
  have hj : Num Γ (fun i => (j i).val) := he.add (d.depth.mul ha)
  have w := Nonunit.basis_row (fun i => (x i).tests) j d.fieldData.prime d.count hj
  have a := Elimination.zero_row (fun i => (Coordinates.fromBasis (x i).tests).tests)
    (Nonunit.basis_width (fun i => (x i).tests) d.count)
  apply (Word.iteEq hb hc w a).congr
  intro i
  rw [(x i).coefficient]
  split <;> rfl

end Dimensions

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

