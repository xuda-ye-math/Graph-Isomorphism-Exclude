module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Expand

@[expose] public section

/-!
# Computing entries of the inverse of a displayed lift
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Dimensions

variable (d : Dimensions Γ x)
include d

variable {T : ∀ i, (x i).V ≃ₗ[(x i).F] (x i).V} (h : Matrices Γ x T)
include h


theorem expanded_entry (j q : ∀ i, Fin (x i).width)
    (hj : Num Γ (fun i => (j i).val)) (hq : Num Γ (fun i => (q i).val)) :
    Coeff Γ (fun i => (x i).vectors.repr
      ((x i).expand (T i) ((x i).vectors (j i))) (q i)) := by
  obtain ⟨ha,hb⟩ := d.pair j hj
  obtain ⟨hc,he⟩ := d.pair q hq
  let z := fun i => (x i).e (j i).divNat
  let w := fun i => (x i).D.basis.repr (T i ((x i).D.basis (j i).modNat)) (q i).modNat
  have a := d.fieldData.entry (fun i => (j i).divNat) ha
  have b := d.entry h (fun i => (q i).modNat) (fun i => (j i).modNat) he hb
  have c := field (x := x) (fun i => z i * w i) (d.fieldData.mul z w a b)
    (fun i => (q i).divNat) hc
  exact c.congr fun i => ((x i).expanded_at (T i) (j i) (q i)).symm

theorem expanded_vector (j : ∀ i, Fin (x i).width)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).bits ((x i).expand (T i) ((x i).vectors (j i)))) := by
  let n := fun i => (x i).width
  exact pack_residues (k := n) (p := fun i => (x i).p) (V := fun i => (x i).V)
    (fun i => (x i).vectors) (fun i => (x i).expand (T i) ((x i).vectors (j i))) d.width
    ((d.liftFin n).expanded_entry (h.liftFin n) (fun z => j z.1) Sigma.snd
      (hj.liftFin n) (Num.finIndex Γ n))

theorem expanded : Word Γ (fun i => (x i).columns (T i)) := by
  let n := fun i => (x i).width
  exact Standard.columns (p := fun i => (x i).p) (n := n)
    (V := fun i => (x i).V) (W := fun i => (x i).V) (fun i => (x i).vectors) d.width
    (fun i => (x i).coords.tests) (fun i => (x i).expand (T i))
    ((d.liftFin n).expanded_vector (h.liftFin n) Sigma.snd (Num.finIndex Γ n))

theorem inverse (a j : ∀ i, Fin (x i).n)
    (ha : Num Γ (fun i => (a i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).matrix (T i).symm (a i) (j i)) := by
  let b := fun i => (x i).vectors
  let c := fun i => (x i).coords
  have n := Nonunit.basis_width b d.width
  have w := Operators.inverse c c (fun i => (x i).expand (T i)) (fun i => (x i).D.basis (j i))
    d.fieldData.prime n n (Nonunit.basis_rows b d.fieldData.prime d.width)
    (d.expanded h) (d.basis j hj)
  exact d.recover (fun i => (T i).symm ((x i).D.basis (j i))) w a ha

end Dimensions

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

