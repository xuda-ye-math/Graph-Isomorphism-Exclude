module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCharge
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSilentAnswer
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCompute
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupReverse

@[expose] public section

/-! # One paid step across a kernel-fixed quotient -/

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
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Session} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem band {j : α → ℕ} (hj : Num Γ j)
    (c : ∀ i, GeneratorCoset (s i).G) (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (v : Session.Read Γ (fun i => (s i).tail (c i))) :
    Split Γ (fun i => (d i).band (j i) (c i)) := by
  have t := h.layer hj
  exact ⟨t.up.tail c hr v,t.projection.pushRows _ (h.level (hj.add (Num.const Γ 1)))⟩


theorem step {j : α → ℕ} (hj : Num Γ j)
    (q : Session.Bill Γ s (fun _ => 0) (fun i => ((d i).layer (j i+1)).up.fibre)) :
    Session.Bill Γ s (fun i => (d i).cost (j i)) (fun i => ((d i).layer (j i)).up.fibre) := by
  have t : Session.Bill Γ s (fun i => 0 + (d i).cost (j i))
      (fun i => ((d i).layer (j i)).up.fibre) := by
    refine q.bind h.source (n := fun i => (d i).cost (j i)) ?_ ?_
    · intro i g hg
      exact (((d i).layer (j i+1)).up_iff g).mpr ((d i).nested (j i)
        ((((d i).layer (j i)).up_iff g).mp hg))
    intro β Δ e inc c hc hr v
    have z := (h.pull inc).band (hj.weaken inc) c hr v
    have a := z.inside (fun i => (d (e i)).band_contains (j (e i)) (c i) (hc i))
    have b := a.silentAnswer (fun i => (d (e i)).band_silent (j (e i)) (c i) (hc i))
    exact (b.widen (fun i => ((d (e i)).payAt (j (e i)) (c i) (hc i)).le)).change
      (fun i => (Slice.same _ _).trans (tail_eq _ _))
  exact t.widen (fun _ => (zero_add _).le)

theorem primary (hp : ∀ i, IsPGroup (s i).p (s i).f.ker) :
    Session.Bill Γ s (fun i => 2*(d i).n) (fun i => (d i).fibre) := by
  have z := h.source.reverse h.base.size (fun i j => ((d i).layer j).up.fibre)
    (fun i => (d i).cost) (fun i => (d i).mass) (fun i => (d i).begin_eq (hp i))
    (fun i => (d i).inc) (fun inc j hj q => (h.pull inc).step hj q)
  exact (z.widen fun i => (d i).bound).change (fun i => (d i).final_eq)
end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
