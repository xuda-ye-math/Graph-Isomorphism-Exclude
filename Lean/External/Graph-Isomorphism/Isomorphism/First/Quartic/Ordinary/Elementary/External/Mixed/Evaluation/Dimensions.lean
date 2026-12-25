module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Act
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Conjugate

@[expose] public section

/-!
# Computable dimensions, scalar coordinates and block indices
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell

structure Dimensions {α : Type} (Γ : Formula.Context α) (x : α → Cell) : Prop where
  fieldData : Nonunit.Visible Γ (fun i => (x i).e)
  n : Num Γ (fun i => (x i).n)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Dimensions

variable (d : Dimensions Γ x)
include d


theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (hk : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Dimensions Δ (x ∘ e) :=
  ⟨d.fieldData.weaken (e := e) ⟨k,hk⟩,d.n.pull e k hk⟩

theorem liftFin (m : α → ℕ) : Dimensions (Γ.bindFin m) (x ∘ Sigma.fst) :=
  d.pull Sigma.fst some (fun _ _ => rfl)

theorem width : Num Γ (fun i => (x i).width) := d.fieldData.size.mul d.n

theorem depth : Num Γ (fun i => (x i).depth) := d.fieldData.size.mul (d.n.mul d.n)

theorem count : Num Γ (fun i => (x i).count) := d.width.mul d.depth

theorem split (j : ∀ i, Fin (x i).count) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).divNat.val) ∧ Num Γ (fun i => (j i).modNat.val) :=
  RestoreRAM.indices (m := fun i => (x i).width) d.depth j hj

theorem pair (j : ∀ i, Fin (x i).width) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).divNat.val) ∧ Num Γ (fun i => (j i).modNat.val) :=
  RestoreRAM.indices (m := fun i => (x i).k) d.n j hj

theorem triple (j : ∀ i, Fin (x i).depth) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).divNat.val) ∧ Num Γ (fun i => (j i).modNat.divNat.val) ∧
      Num Γ (fun i => (j i).modNat.modNat.val) := by
  obtain ⟨a,b⟩ := RestoreRAM.indices (m := fun i => (x i).k) (d.n.mul d.n) j hj
  exact ⟨a,RestoreRAM.indices (m := fun i => (x i).n) d.n (fun i => (j i).modNat) b⟩

theorem read (w : ∀ i, (x i).V) (h : CoordinatesAt Γ x w)
    (j : ∀ i, Fin (x i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).coordinate (w i) (j i)) :=
  let f := fun i => (x i).coordinate (w i)
  Archive.Records.index (f := id) (xs := f) (Archive.array (xs := f) (f := id) d.n h) j hj

omit d in
theorem field (c : ∀ i, (x i).F) (hc : Word Γ (fun i => (x i).scalar (c i)))
    (j : ∀ i, Fin (x i).k) (hj : Num Γ (fun i => (j i).val)) :
    Coeff Γ (fun i => (x i).e.repr (c i) (j i)) :=
  basis_residue (c := fun i => (x i).e) (v := c) hc (r := j) hj

end Dimensions

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

