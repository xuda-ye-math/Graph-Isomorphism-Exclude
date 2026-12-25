module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationShift
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationActive

@[expose] public section

/-! # Compute the origin by one injective prime system -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.shift (a : ∀ i, (d i).Central) (live : ∀ i, ¬(d i).silent) :
    ∃ v : ∀ i, (d i).V, Word Γ (fun i => BasisRAM.vector (d i).b (v i)) ∧
      ∀ i g, (d i).f g - ((d i).ρ.act g (v i) - v i) ∈ (d i).offsets := by
  obtain ⟨k,hk,ne,hw⟩ := h.active live
  have inj := fun i => (d i).invertible (a i) (k i) (hk i) (ne i)
  let _ : ∀ i, Finite (d i).V := fun i => by
    let _ := (d i).finite
    exact Module.finite_of_finite (ZMod (s i).p)
  choose v hv using fun i => Finite.surjective_of_injective (inj i) ((d i).f (k i))
  refine ⟨v,?_,fun i g => (d i).shift (a i) (k i) (hk i) (ne i) (v i) (hv i) g⟩
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have w : BasisRAM.Map Γ (fun i => (d i).b) (fun i => (d i).b)
      (fun i => (d i).difference (k i)) := by
    let n := fun i => (d i).n
    refine ⟨h.base,h.base,h.base.collect _ _ ?_⟩
    exact Elimination.sub_row (h.base.prime.liftFin n)
      (((h.action inc k hw).liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
      ((h.base.liftFin n).entry Sigma.snd (Num.finIndex Γ n))
  exact w.back inj v ((h.change inc k hw).congr fun i =>
    congrArg (BasisRAM.vector (d i).b) (hv i).symm)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
