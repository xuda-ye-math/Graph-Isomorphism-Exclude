module

public import Isomorphism.LogSquared.CoordinateRAM.PlaneWord

@[expose] public section

/-! # Recover the residual list at any admissible depth by bounded iteration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

open GI.LogSquared.Coordinates.Native.PlaneScan
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {S : ∀ i, Stage (A i)}

theorem stageForward (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) (hd : ∀ i, 3 ≤ (S i).dim) :
    Word Γ (fun i => stageWord (S i).step) := by
  have eq (i) : (S i).step = (S i).after ((S i).plane (hd i)) := by
    rw [Stage.step,dite_eq_left (hd i)]
  simp only [eq]
  exact stepStage s a w hd

theorem stageAt (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) {j : α → ℕ} (hj : Num Γ j)
    (bound : ∀ i, 2 * j i < (S i).dim) :
    Word Γ (fun i => stageWord ((S i).walk (j i))) := by
  let l := fun i r => stageWord ((S i).walk r)
  refine Word.iterateFin (v := l) w hj ?_ w.length (fun i r _ => stageLength (S i) r)
  let Δ := (Γ.bindFin j).adjoin (fun z => l z.1 z.2.val)
  have u : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  let R := fun z : Σ i, Fin (j i) => (S z.1).walk z.2.val
  have x : Word Δ (fun z => stageWord (R z)) := Word.input Δ none
  have ha : Grid Δ (fun z => B z.1) (fun z => m z.1) (fun z => A z.1) :=
    Word.weaken (w := fun i => (B i).matrix (A i)) a u
  have hd (z : Σ i, Fin (j i)) : 3 ≤ ((S z.1).walk z.2.val).dim := by
    have := bound z.1
    have := z.2.isLt
    have := (S z.1).walk_dim z.2.val (by omega)
    omega
  have next := stageForward (Γ := Δ) (B := fun z => B z.1) (m := fun z => m z.1)
    (A := fun z => A z.1) (S := R)
    (ColumnPlay.spacePull s u) ha x hd
  exact next.congr fun z => congrArg (stageWord (B := B z.1) (A := A z.1))
    (show ((S z.1).walk z.2.val).step = (S z.1).walk (z.2.val+1) from
      ((S z.1).walk_add z.2.val 1).symm)

theorem firstStage [∀ i, Fintype (B i).K] (s : Space Γ B m) (a : Grid Γ B m A)
    (hq : ∀ i, nonsingular (quadratic (A i))) :
    Word Γ (fun i => stageWord (Stage.initial (B i).table (hq i))) :=
  (initial s a).rows

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
