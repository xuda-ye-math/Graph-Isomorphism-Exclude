module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriodRead

@[expose] public section

/-! # Locate the first nonidentity kernel matrix, or certify linear silence -/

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

theorem silent_iff : d.silent ↔ ∀ j : Fin s.rows.length, s.rows.get j ∈ d.ρ.left.ker := by
  constructor
  · intro u j
    exact (d.stationary _).mpr (LinearMap.ext
      (u _ (s.exact_rows.le (Subgroup.subset_closure (List.get_mem _ _)))))
  intro u
  have sub : listGroup s.rows ≤ d.ρ.left.ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact u j
  intro g hg v
  exact LinearMap.congr_fun ((d.stationary g).mp (sub (s.exact_rows.ge hg))) v

theorem first_active (h : ¬d.silent) :
    ∃ j : Fin s.rows.length, s.rows.get j ∉ d.ρ.left.ker ∧
      ∀ i : Fin s.rows.length, i.val < j.val → ¬ s.rows.get i ∉ d.ρ.left.ker := by
  let l := Finset.univ.filter fun j : Fin s.rows.length => s.rows.get j ∉ d.ρ.left.ker
  have ne : l.Nonempty := by
    obtain ⟨j,hj⟩ := not_forall.mp (mt d.silent_iff.mpr h)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨l.min' ne,(Finset.mem_filter.mp (l.min'_mem ne)).2,?_⟩
  intro i hi he
  exact (not_le_of_gt hi) (l.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.idBits :
    Num (Γ.bindFin fun i => (s i).rows.length)
      (fun z => bit ((s z.1).rows.get z.2 ∈ (d z.1).ρ.left.ker)) := by
  let n := fun i => (s i).rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact (h.pull inc).stationary (fun z => (s z.1).rows.get z.2)
    (Atom.Probe.entries (l := fun i => (s i).rows) (f := fun i => (s i).old)
      h.source.kernel h.source.degree)

theorem Read.silentBit : Num Γ (fun i => bit (d i).silent) := by
  have n := Atom.Probe.count (l := fun i => (s i).rows) (f := fun i => (s i).old) h.source.kernel
  apply (BasisRAM.allFin (P := fun i j => (s i).rows.get j ∈ (d i).ρ.left.ker) n h.idBits).congr
  exact fun i => congrArg bit (propext (d i).silent_iff.symm)

theorem Read.active (a : ∀ i, ¬ (d i).silent) :
    ∃ k : ∀ i, (s i).G, (∀ i, k i ∈ (s i).f.ker) ∧
      (∀ i, (d i).ρ.act (k i) ≠ LinearMap.id) ∧ Scan.Table Γ (fun i => (s i).old (k i)) := by
  choose j hj miss using fun i => (d i).first_active (a i)
  have n := Atom.Probe.count (l := fun i => (s i).rows) (f := fun i => (s i).old) h.source.kernel
  have t := firstFin (p := fun i j => (s i).rows.get j ∉ (d i).ρ.left.ker)
    n (bit_not h.idBits) j hj miss
  exact ⟨fun i => (s i).rows.get (j i),
    fun i => (s i).exact_rows.le (Subgroup.subset_closure (List.get_mem _ _)),
    fun i v => hj i (((d i).stationary _).mpr v),
    Atom.Probe.get (l := fun i => (s i).rows) (f := fun i => (s i).old) (i := j)
      h.source.kernel h.source.degree t⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
