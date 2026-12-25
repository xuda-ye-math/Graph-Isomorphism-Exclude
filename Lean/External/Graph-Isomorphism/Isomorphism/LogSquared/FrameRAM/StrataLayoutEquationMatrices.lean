module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPass
public import Isomorphism.LogSquared.FrameRAM.MovesSeries

@[expose] public section

/-! # List the prime matrices of a genuine action -/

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
variable {s : Session} (d : Equation s)

def moves : Moves s.p where
  V := d.V
  n := d.n
  b := d.b
  steps := s.seeds.entries.map (Cut.genuine d.ρ).act

theorem keeps_iff (U : Submodule (ZMod s.p) d.V) : d.moves.Keeps U ↔ d.ρ.Stable U := by
  constructor
  · intro h g
    have l : listGroup s.seeds.entries ≤ d.ρ.subspaces.stabilizer U := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      exact h _ (List.mem_map_of_mem hx)
    exact l (s.seeds.top.ge (Subgroup.mem_top g))
  intro h e he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  exact h x

variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.moves : Moves.Read Γ (fun i => (d i).moves) := by
  let l := fun i => (s i).seeds.entries
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (s i).old) h.source.seeds
  refine ⟨h.base,hn.congr (fun _ => (List.length_map _).symm),?_⟩
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have q := Atom.Probe.entries (l := l) (f := fun i => (s i).old) h.source.seeds h.source.degree
  have w := h.action inc (fun z => (l z.1).get z.2) q
  have t := Affine.collect Codec.nat.list.list l
    (fun i g => (d i).moves.entry ((Cut.genuine (d i).ρ).act g)) hn w.images
  exact t.congr fun i => congrArg Codec.nat.list.list.list.put
    (List.map_map (l := l i) (f := (Cut.genuine (d i).ρ).act)
      (g := (d i).moves.entry)).symm
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
