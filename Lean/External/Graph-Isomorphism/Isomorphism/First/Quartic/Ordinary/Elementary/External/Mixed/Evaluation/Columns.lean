module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Dimensions

@[expose] public section

/-!
# Direct access to vector and matrix entries
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}
variable {v : ∀ i, (x i).V} {T : ∀ i, (x i).V ≃ₗ[(x i).F] (x i).V}

theorem CoordinatesAt.pull (h : CoordinatesAt Γ x v) (e : β → α) (k : Γ.Key → Δ.Key)
    (hk : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    CoordinatesAt Δ (x ∘ e) (fun i => v (e i)) := by
  unfold CoordinatesAt at *
  apply h.pull (Δ := Δ.bindFin fun i => (x (e i)).n) (fun z => ⟨e z.1,z.2⟩) (Option.map k)
  intro j z
  cases j with
  | none => rfl
  | some t => exact hk t z.1

theorem CoordinatesAt.liftFin (h : CoordinatesAt Γ x v) (m : α → ℕ) :
    CoordinatesAt (Γ.bindFin m) (x ∘ Sigma.fst) (fun z => v z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem Matrices.pull (h : Matrices Γ x T) (e : β → α) (k : Γ.Key → Δ.Key)
    (hk : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Matrices Δ (x ∘ e) (fun i => T (e i)) := by
  unfold Matrices at *
  apply h.pull (Δ := Δ.bindFin fun i => (x (e i)).n) (fun z => ⟨e z.1,z.2⟩) (Option.map k)
  intro j z
  cases j with
  | none => rfl
  | some t => exact hk t z.1

theorem Matrices.liftFin (h : Matrices Γ x T) (m : α → ℕ) :
    Matrices (Γ.bindFin m) (x ∘ Sigma.fst) (fun z => T z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem Dimensions.entry (d : Dimensions Γ x) (h : Matrices Γ x T)
    (a j : ∀ i, Fin (x i).n)
    (ha : Num Γ (fun i => (a i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).matrix (T i) (a i) (j i)) := by
  let n := fun i => (x i).n
  let f := fun i j => (x i).matrix (T i) (a i) j
  have col := (d.liftFin n).read (fun z => T z.1 ((x z.1).D.basis z.2))
    h (fun z => a z.1) (ha.liftFin n)
  exact Archive.Records.index (f := id) (xs := f)
    (Archive.array (xs := f) (f := id) d.n col) j hj

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

