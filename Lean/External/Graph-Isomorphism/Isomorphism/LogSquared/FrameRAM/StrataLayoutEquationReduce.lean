module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCentral
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSectionCharge

@[expose] public section

/-! # Reduce every affine comparison to commuting kernel operators -/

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
def CentralCases : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {v : β → Session} {a : ∀ i, Equation (v i)},
    Read Δ a → (∀ i, (a i).Central) →
      Session.Bill Δ v (fun i => 2*(a i).n) (fun i => (a i).fibre)

namespace Read
variable (h : Read Γ d)
include h

theorem quotientPart {j : α → ℕ} (hj : Num Γ j)
    (c : ∀ i, GeneratorCoset (s i).G) (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (v : Session.Read Γ (fun i => (s i).tail (c i))) :
    Split Γ (fun i => (d i).quotientPart (j i) (c i)) := by
  have t := h.chief hj
  exact ⟨t.up.tail c hr v,t.projection.pushRows _ (h.moves.series (hj.add (Num.const Γ 1))).rows⟩


theorem composeStep (run : CentralCases) {j : α → ℕ} (hj : Num Γ j)
    (q : Session.Bill Γ s (fun _ => 0) (fun i => ((d i).chief (j i+1)).up.fibre)) :
    Session.Bill Γ s (fun i => (d i).debitAt (j i)) (fun i => ((d i).chief (j i)).up.fibre) := by
  have t : Session.Bill Γ s (fun i => 0 + (d i).debitAt (j i))
      (fun i => ((d i).chief (j i)).up.fibre) := by
    refine q.bind h.source (n := fun i => (d i).debitAt (j i)) ?_ ?_
    · intro i g hg
      exact (((d i).chief (j i+1)).up_iff g).mpr ((d i).le_next (j i)
        ((((d i).chief (j i)).up_iff g).mp hg))
    intro β Δ e view c hc hr v
    have z := (h.pull view).quotientPart (hj.weaken view) c hr v
    have a := z.inside (fun i => (d (e i)).quotient_contains (j (e i)) (c i) (hc i))
    have b := run a (fun i => (d (e i)).central_part (j (e i)) (c i) (hc i))
    exact (b.widen (fun i => ((d (e i)).ticket (j (e i)) (c i) (hc i)).le)).change
      (fun i => (Slice.same _ _).trans (tail_eq _ _))
  exact t.widen (fun _ => (zero_add _).le)

theorem solve (run : CentralCases) :
    Session.Bill Γ s (fun i => 2*(d i).n) (fun i => (d i).fibre) := by
  have z := h.source.reverse h.base.size (fun i j => ((d i).chief j).up.fibre)
    (fun i => (d i).debitAt) (fun i => (d i).valueAt) (fun i => (d i).above_full)
    (fun i => (d i).increase) (fun view j hj q => (h.pull view).composeStep run hj q)
  exact (z.widen fun i => (d i).totalCost).change (fun i => (d i).above_bottom)
end Read

theorem service (run : CentralCases) : Service := fun h => h.solve run
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
