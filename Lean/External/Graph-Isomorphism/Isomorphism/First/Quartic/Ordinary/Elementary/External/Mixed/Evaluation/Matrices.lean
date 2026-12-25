module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Inverse
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Columns

@[expose] public section

/-!
# Assembling the genuine prime action from projective lift matrices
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


theorem conjugate (k l : ∀ i, Fin (x i).depth)
    (hk : Num Γ (fun i => (k i).val)) (hl : Num Γ (fun i => (l i).val)) :
    Coeff Γ (fun i => (x i).operators.repr
      ((T i).symm.conj ((x i).operators (l i))) (k i)) := by
  obtain ⟨h₁,h₂,h₃⟩ := d.triple k hk
  obtain ⟨h₄,h₅,h₆⟩ := d.triple l hl
  have a := d.fieldData.entry (fun i => (l i).divNat) h₄
  have b := d.entry h (fun i => (l i).modNat.modNat) (fun i => (k i).modNat.modNat) h₆ h₃
  have c := d.inverse h (fun i => (k i).modNat.divNat) (fun i => (l i).modNat.divNat) h₂ h₅
  have w := d.fieldData.mul _ _ (d.fieldData.mul _ _ a b) c
  exact (field (x := x) _ w (fun i => (k i).divNat) h₁).congr fun i =>
    ((x i).conjugated (T i) (k i) (l i)).symm

variable (g : ∀ i, (x i).Y.ambient)
    (e : ∀ i, ∃ c : (x i).Fˣ, ∀ v, T i v = (c : (x i).F) • (x i).D.model.act (g i) v)
include e

set_option maxRecDepth 4000 in
theorem image (r : ∀ i, Fin (x i).count) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (x i).job.row ((x i).job.action (g i) (r i))) := by
  let n := fun i => (x i).count
  have p := d.liftFin n
  obtain ⟨ha,hb⟩ := d.split r hr
  obtain ⟨hc,he⟩ := p.split Sigma.snd (Num.finIndex Γ n)
  have q := p.conjugate (h.liftFin n) (fun z => (r z.1).modNat)
    (fun z => z.2.modNat) (hb.liftFin n) he
  exact pack_residues (k := n) (p := fun i => (x i).p) (V := fun i => (x i).U)
    (fun i => (x i).tests) (fun i => (x i).job.action (g i) (r i)) d.count
    ((Coeff.iteEq (ha.liftFin n) hc q (Coeff.zero _ _)).congr fun z =>
      ((x z.1).acted (g z.1) (T z.1) (e z.1) (r z.1) z.2).symm)

theorem action : Word Γ (fun i => Mail.matrix (x i).job (g i)) := by
  let n := fun i => (x i).count
  exact Mail.basisMatrix (x := fun i => (x i).job) g d.count
    ((d.liftFin n).image (h.liftFin n) (fun z => g z.1) (fun z => e z.1) Sigma.snd
      (Num.finIndex Γ n))

end Dimensions

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

