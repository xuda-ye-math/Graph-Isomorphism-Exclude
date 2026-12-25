module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquation

@[expose] public section

/-! # Read a list of linear action matrices from arbitrary labelled permutations -/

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
open GI.RAM.Quartic.Elimination
variable {α : Type} {Γ : Formula.Context α}
    {V G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}

theorem listActions (r : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (t : ∀ i, H i →* G i) (l : ∀ i, List (H i)) (a : ∀ i, G i →* Perm (n i))
    (h : BasisRAM.Shown Γ b) (hn : Num Γ n) (k : PermList Γ (fun i => (l i).map ((a i).comp (t i))))
    (act : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => a (e i) (g i)) →
        BasisRAM.Map Δ (fun i => b (e i)) (fun i => b (e i))
          (fun i => (r (e i)).act (g i))) :
    Actions Γ (fun i => (r i).comap (t i)) (fun i => BasisRAM.axes (b i)) l := by
  refine ⟨h.prime,h.width,h.basis,Atom.Probe.count (l := l) (f := fun i => (a i).comp (t i)) k,?_⟩
  have inc : Inclusion Γ (Γ.bindFin fun i => (l i).length) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have u := Atom.Probe.entries (l := l) (f := fun i => (a i).comp (t i)) k hn
  exact (act inc (fun z => t z.1 ((l z.1).get z.2)) u).images
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
