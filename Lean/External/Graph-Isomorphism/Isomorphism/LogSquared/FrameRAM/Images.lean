module

public import Isomorphism.LogSquared.FrameRAM.Given
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRunBatch

@[expose] public section

/-! # Conjugation tables on the generators of the solvable subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

namespace Leaf
variable (s : Leaf)

attribute [local instance] Node.restrict Node.tower dec
variable {b : α → Leaf}
namespace Given
variable (h : Given Γ b)
include h

theorem image (k : ∀ i, (b i).K)
    (hk : Scan.Table Γ (fun i => (b i).act (k i))) :
    Word Γ (fun i => (b i).job.rows ((b i).job.images (k i))) := by
  let : ∀ i, Module (b i).a.Z (End (b i).a.F (b i).a.V) :=
    fun i => Module.compHom _ (algebraMap (b i).a.Z (b i).a.F)
  let : ∀ i, IsScalarTower (b i).a.Z (b i).a.F (End (b i).a.F (b i).a.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let A := fun i => (b i).a.operator (k i).val
  let c := fun i => (b i).a.B.field
  let v := fun i => (b i).a.B.space
  let B := fun i => unitsBasis (v i)
  have ad := readActions v h.node.field h.node.n A (h.node.forward (fun i => (k i).val) hk)
  have r : NativeEntries c B Γ (fun i j => (A i).conj (B i j)) :=
    conjugateRows c v h.node.field h.node.n A ad.1 ad.2
  exact imageWord c B (h.node.n.mul h.node.n) h.node.field.size
    (fun i => (A i).conj.toLinearMap)
    (digits c B h.node.field (fun i j => (A i).conj (B i j)) r)

theorem matrices : Word Γ (fun i => (b i).job.matrices) := by
  refine runBatch (fun i => (b i).job) h.node.degree h.numbered ?_
  intro β Δ e inc k hk
  apply (h.pull inc).image k
  exact Word.congr hk fun i => congrArg (fun ρ : (b (e i)).K →* Perm (b (e i)).a.degree =>
    (Codec.permutation _).put (ρ (k i))) (b (e i)).numbered

end Given

end Leaf

end GI.LogSquared.FrameRAM
end
