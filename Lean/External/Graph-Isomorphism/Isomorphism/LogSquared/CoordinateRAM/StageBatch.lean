module

public import Isomorphism.LogSquared.CoordinateRAM.StageCuts

@[expose] public section

/-! # Run the complete projector batch using rows of the ambient isometry group -/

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

open GI.FiniteAlgebra GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open TensorPlay (Reversible Operates IndexedOps Entries PolarRow)
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}

open GI.LogSquared.Coordinates.Native.PlaneScan
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {S : ∀ i, Stage (A i)}

variable {ρ : ∀ i, ProjectiveRight (K i) (GI.Orthogonal.omegaGroup (quadratic (A i)))
      (Dual (K i) (V i))}
    (h : RowAccess Γ c b (fun i => LinearMap.id (R := (B i).K)) (fun i => quadratic (A i)) ρ)

variable (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) (hd : ∀ i, 20 ≤ (S i).dim)
include s a w

include h

theorem stageSlides :
    Slides Γ c b (fun i => ((S i).three (hd i)).embed)
      (fun i => (ρ i).comap (S i).back)
      (fun i => ((S i).frame (hd i)).heads (S i).regular
        (le_trans (by decide : 7 ≤ 20) (hd i))) :=
  (stageAction h S).slides s (fun i => (S i).frame (hd i)) (fun i => (S i).regular)
    (fun i => le_trans (by decide : 7 ≤ 20) (hd i))
    (readLeft (S := S) s a w hd) (readRight (S := S) s a w hd)

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)
    (hc : Nonunit.Visible Γ c)

include base hc in
theorem stageBatch :
    PolarRow Γ c b (fun i => (S i).batch (l i) (parameters (B i)) (ρ i) (hd i)) := by
  have d := displayStage (S := fun i => (S i).three (hd i)) s a (readThree (S := S) s a w hd)
  exact batchRow (fun i => (S i).frame (hd i)) (fun i => (S i).counted (hd i))
    (fun i => (S i).regular) (fun i => ((S i).three (hd i)).regular) hd
    (fun i => (ρ i).comap (S i).back) l base (stageSlides (S := S) h s a w hd)
    (readFourth (S := S) s a w hd) d.ground (fun i => ((S i).three (hd i)).table) d.rows hc

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
