module

public import Isomorphism.LogSquared.ModelRAM.Determinant

@[expose] public section

/-! # Entrywise equality, transposes and matrix products -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

theorem Grid.eq (h : Grid Γ u m A) (k : Grid Γ u m B) (s : Space Γ u m) :
    Num Γ (fun i => bit (A i = B i)) := by
  apply (bit_forall s.dim (q := fun i j => A i j = B i j)
    (h.rows.eq k.rows (s.lift m))).congr
  intro i
  apply congrArg bit
  apply propext
  exact ⟨fun e => Matrix.ext fun j => congrFun (e j),fun e j => by rw [e]⟩

theorem Grid.transpose (h : Grid Γ u m A) (s : Space Γ u m) :
    Grid Γ u m (fun i => (A i).transpose) := by
  apply grid s.dim
  apply line (s.dim.liftFin m)
  let n := fun z : Σ i, Fin (m i) => m z.1
  exact (h.lift m).rows.get (fun z => z.1.2) ((Num.finIndex Γ m).liftFin n)

theorem Grid.mul (h : Grid Γ u m A) (k : Grid Γ u m B) (s : Space Γ u m) :
    Grid Γ u m (fun i => A i * B i) := by
  apply grid s.dim
  apply line (s.dim.liftFin m)
  let n := fun z : Σ i, Fin (m i) => m z.1
  have d := (s.lift m).lift n
  have r := (h.rows.lift n).dot (((k.transpose s).lift m).rows) d
  exact r

theorem Grid.frobenius {q : α → ℕ} (h : Grid Γ u m A) (s : Space Γ u m) (hq : Num Γ q) :
    Grid Γ u m (fun i => (A i).map (· ^ q i)) := by
  apply grid s.dim
  apply line (s.dim.liftFin m)
  let n := fun z : Σ i, Fin (m i) => m z.1
  exact h.rows.entries.pow ((s.field.lift m).lift n) ((hq.liftFin m).liftFin n)

end GI.LogSquared.Wide.Wire.ModelPlay
end
