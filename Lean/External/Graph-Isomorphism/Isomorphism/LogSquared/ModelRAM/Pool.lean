module

public import Isomorphism.LogSquared.ModelRAM.Ambient

@[expose] public section

/-! # Filtering and deduplicating a variable matrix table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def Pool (Γ : Formula.Context α) (u : α → Format) (m : α → ℕ)
    (l : ∀ i, List (Matrix (Fin (m i)) (Fin (m i)) (u i).K)) :=
  Archive.Visible Γ (fun i => (u i).matrix) l

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

variable {l : ∀ i, List (Matrix (Fin (m i)) (Fin (m i)) (u i).K)}

theorem Pool.entries (h : Pool Γ u m l) :
    Grid (Γ.bindFin fun i => (l i).length) (fun z => u z.1) (fun z => m z.1)
      (fun z => (l z.1).get z.2) :=
  Archive.Visible.entries (l := l) (f := fun i => (u i).matrix) h

theorem Pool.lift (h : Pool Γ u m l) (n : α → ℕ) :
    Pool (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1) (fun z => l z.1) :=
  Archive.Visible.liftFin (l := l) (f := fun i => (u i).matrix) h n

theorem Pool.dedup (h : Pool Γ u m l) (s : Space Γ u m) :
    Pool Γ u m (fun i => (l i).dedup) := by
  let n := fun i => (l i).length
  let k := fun z : Σ i, Fin (n i) => n z.1
  apply Archive.Visible.dedup (l := l) (f := fun i => (u i).matrix) h
  exact (h.entries.lift k).eq (h.lift n).entries ((s.lift n).lift k)

theorem Space.nonsingular (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Pool Γ u m (fun i => ((arrays (u i).table.rows (m i)).filter
      fun A => decide (A.det ≠ 0)).dedup) := by
  let n := fun i => (arrays (u i).table.rows (m i)).length
  have a : Pool Γ u m (fun i => arrays (u i).table.rows (m i)) := s.matrices
  have d := s.lift n
  have v := a.entries.det d (fun z => pos z.1)
  apply Pool.dedup _ s
  exact s.matrices.filter (fun _ A => decide (A.det ≠ 0))
    ((bit_not (v.eq d.field.null d.field)).congr fun _ =>
      congrArg bit (propext decide_eq_true_iff).symm)

theorem Space.unimodular (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Pool Γ u m (fun i => ((arrays (u i).table.rows (m i)).filter
      fun A => decide (A.det = 1)).dedup) := by
  let n := fun i => (arrays (u i).table.rows (m i)).length
  have a : Pool Γ u m (fun i => arrays (u i).table.rows (m i)) := s.matrices
  have d := s.lift n
  have v := a.entries.det d (fun z => pos z.1)
  apply Pool.dedup _ s
  exact s.matrices.filter (fun _ A => decide (A.det = 1))
    ((v.eq d.field.unit d.field).congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)

end GI.LogSquared.Wide.Wire.ModelPlay
end
