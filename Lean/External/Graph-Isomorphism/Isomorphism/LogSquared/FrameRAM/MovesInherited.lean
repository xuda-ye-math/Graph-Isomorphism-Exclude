module

public import Isomorphism.LogSquared.FrameRAM.MovesDisplay
public import Isomorphism.LogSquared.FrameRAM.MovesDescent

@[expose] public section

/-! # Read the generator matrices on both induced spaces -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable {u : ∀ i, (a i).Space} (h : Display Γ u)
include h

theorem Display.inside : Read Γ (fun i => (u i).inside) := by
  refine assemble h.includeMap.source (h.size.congr (fun i => (u i).inner_size.symm)) ?_
  intro β Δ e inc j hj
  let v := fun i => u (e i)
  have r := h.pull inc
  have k := r.toRead.atStep (fun i => (j i).cast (v i).inner_size) hj
  exact (r.includeMap.thenMap k).factor r.includeMap (fun i => (v i).U.subtype_injective)
    (fun i => ((v i).inside.steps.get (j i)).toLinearMap) (fun i => (v i).inner_step (j i))

theorem Display.up : Read Γ (fun i => (u i).up) := by
  refine assemble h.projection.target (h.size.congr (fun i => (u i).upper_size.symm)) ?_
  intro β Δ e inc j hj
  let v := fun i => u (e i)
  have r := h.pull inc
  have k := r.toRead.atStep (fun i => (j i).cast (v i).upper_size) hj
  have f := (r.sectionMap.thenMap k).thenMap r.projection
  refine ⟨f.source,f.target,f.images.congr ?_⟩
  intro i
  have he : (v i).U.mkQ.comp
        (((a (e i)).steps.get ((j i).cast (v i).upper_size)).toLinearMap.comp (v i).rep) =
        ((v i).up.steps.get (j i)).toLinearMap := LinearMap.ext ((v i).up_step (j i))
  exact congrArg (BasisRAM.columns (v i).up.b (v i).up.b) (congrArg DFunLike.coe he)
end Moves

end Node

end GI.LogSquared.FrameRAM
end
