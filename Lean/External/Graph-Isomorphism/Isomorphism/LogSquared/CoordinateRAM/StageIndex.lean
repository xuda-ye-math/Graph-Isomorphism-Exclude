module

public import Isomorphism.LogSquared.CoordinateRAM.StageBatch

@[expose] public section

/-! # Recover a requested row by a bounded prefix of plane removals -/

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
    (w : Word Γ (fun i => stageWord (S i)))
include s a w

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)
    (hc : Nonunit.Visible Γ c)

include h base hc

theorem indexBatch {j : α → ℕ} (hj : Num Γ j) (bound : ∀ i, 8*j i+20 ≤ (S i).dim) :
    PolarRow Γ c b (fun i => ((S i).walk (4*j i)).batch (l i)
      (parameters (B i)) (ρ i) ((S i).index_dim (j i) (bound i))) := by
  have d := stageAt (S := S) s a w ((Num.const Γ 4).mul hj)
    (fun i => by have := bound i; omega)
  exact stageBatch (S := fun i => (S i).walk (4*j i)) h s a d
    (fun i => (S i).index_dim (j i) (bound i)) l base hc

theorem stageRows (size : Num Γ (fun i => (S i).dim)) :
    TensorPlay.PolarRows Γ c b (fun i =>
      (S i).batches (l i) (parameters (B i)) (ρ i) (S i).dim le_rfl) := by
  refine ⟨(depth size).congr fun i => ((S i).batches_length _ _ _ _ _).symm,?_⟩
  intro β Δ e u j hj
  let d := fun z => S (e z)
  have bound (z : β) : 8*(j z).val+20 ≤ (d z).dim := by
    have ht := (j z).isLt.trans_le ((S (e z)).batches_length (l (e z))
      (parameters (B (e z))) (ρ (e z)) _ le_rfl).le
    unfold d
    omega
  have t : Grid Δ (fun z => B (e z)) (fun z => m (e z)) (fun z => A (e z)) :=
    Word.weaken (w := fun i => (B i).matrix (A i)) a u
  have q := indexBatch (S := d) (h.pull u) (ColumnPlay.spacePull s u) t (w.weaken u)
    (fun z => l (e z)) (fun z => base (e z)) (hc.weaken u) hj bound
  have eq (z) := (S (e z)).at_batch (l (e z)) (parameters (B (e z))) (ρ (e z))
    _ le_rfl (j z) (bound z)
  simp only [eq]
  exact q

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
