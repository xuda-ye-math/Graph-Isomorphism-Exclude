module

public import Isomorphism.LogSquared.ModelRAM.Space

@[expose] public section

/-! # Ordered square arrays and the exact trial output -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {u : α → Format} {m : α → ℕ}

def Format.matrix (b : Format) {k : ℕ} (A : Matrix (Fin k) (Fin k) b.K) :=
  packRow (packRow b.pack) (fun i => A i)

theorem Space.matrices (s : Space Γ u m) :
    Archive.Visible Γ (fun i => (u i).matrix)
      (fun i => arrays (u i).table.rows (m i)) := by
  have w : Num Γ (fun i => (tuples (u i).table.rows (m i)).length ^ m i) :=
    s.count.congr fun i => by rw [tuples_size,← pow_mul]; rfl
  have pos (i) : 0 < (tuples (u i).table.rows (m i)).length := by
    rw [tuples_size]
    exact pow_pos (u i).size_pos _
  have v := tuple_rows s.rows s.dim w pos
  apply Archive.Records.congr v
  intro i
  dsimp only
  rw [arrays,List.map_map]
  rfl

theorem trial_arrays {t : α → ℕ} (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) :
    Archive.Visible Γ (fun i => (Format.ofTrial (j i)).matrix)
      (fun i => arrays (Format.ofTrial (j i)).table.rows (j i).val.m) :=
  (space n j h).matrices

end GI.LogSquared.Wide.Wire.ModelPlay
end
