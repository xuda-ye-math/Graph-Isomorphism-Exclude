module

public import Isomorphism.LogSquared.CoordinateRAM.StageIndex

@[expose] public section

/-! # The full ordered schedule is readable from the ambient quadratic matrix -/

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

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)
    (hc : Nonunit.Visible Γ c)

variable [∀ i, Fintype (B i).K] (s : Space Γ B m) (a : Grid Γ B m A)
    (hq : ∀ i, nonsingular (quadratic (A i)))
include h base hc s a

theorem ambientRows :
    TensorPlay.PolarRows Γ c b (fun i =>
      (ordered (quadratic (A i)) (Readout.rows (B i).table (Equiv.refl (Fin (m i))))
        (Readout.full _ _) (hq i)).rows (l i) (parameters (B i)) (ρ i)) := by
  let T := fun i => Stage.initial (B i).table (hq i)
  have d : Num Γ (fun i => (T i).dim) :=
    s.dim.congr fun i => (Stage.initial_dim (B i).table (hq i)).symm
  exact stageRows (S := T) h s a (firstStage s a hq) l base hc d

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
