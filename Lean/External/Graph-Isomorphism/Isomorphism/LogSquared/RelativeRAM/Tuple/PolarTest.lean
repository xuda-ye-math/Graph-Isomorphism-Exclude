module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Polar

@[expose] public section

/-! # Enumerating the original columns and testing the natural action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual Matrix
open scoped MatrixGroups
variable {u : α → Format} {m : α → ℕ}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {p : ∀ i, PolarData (u i) (m i)}

theorem polar_rows (s : Space Γ u m) (p : ∀ i, PolarData (u i) (m i)) :
    Archive.Visible Γ (fun i => (p i).letters.code) (fun i => (p i).letters.u.elements) := by
  apply Archive.Records.congr s.rows
  intro i
  change _ = ((tuples (u i).table.rows (m i)).map (fun x => x ∘ (p i).index.symm)).map
    (fun x => packRow (u i).pack (x ∘ (p i).index))
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [Function.comp_def]

theorem polar_choices (s : Space Γ u m) (p : ∀ i, PolarData (u i) (m i)) :
    Archive.Visible Γ (fun i => TuplePlay.pack (p i).letters.code)
      (fun i => options (p i).letters.u.elements (m i)) := by
  have h (i) : (p i).letters.u.elements.length = (u i).size ^ m i :=
    (List.length_map _).trans (tuples_size _ _)
  apply option_rows (polar_rows s p) s.dim
  · exact s.count.congr fun i => by rw [h,pow_mul]
  exact fun i => by rw [h]; exact pow_pos (u i).size_pos _

theorem polar_test (s : Space Γ u m)
    (g : ∀ i, (p i).K) (h : Grid Γ u m (fun i => (p i).coords.matrix (g i)))
    (x : ∀ i, (p i).I → (u i).K) (hx : Word Γ (fun i => (p i).letters.code (x i))) :
    Num Γ (fun i => bit ((p i).letters.σ.act (x i) (g i) = x i)) := by
  have w : Line Γ u m (fun i => x i ∘ (p i).index) := hx
  exact ((h.mulVec w s).eq w s).congr fun i => congrArg bit
    (propext ((p i).fixed (x i) (g i))).symm

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
