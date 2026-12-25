module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryLoop

@[expose] public section

/-! # Full and empty answers without recursive charges -/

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

namespace Session
variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {A B : ∀ i, Set (s i).G} {m n : α → ℕ}

def initial (t : Session) {S : Set t.G} (u : S = Set.univ) : Stack.Reply S where
  answer := some ⟨t.seeds.entries,1⟩
  sound := by
    rw [u]
    apply Set.eq_univ_of_forall
    intro g
    change g*1⁻¹ ∈ listGroup t.seeds.entries
    rw [t.seeds.top]
    exact Subgroup.mem_top _
  short := by
    rintro c e
    cases e
    exact t.seeds.short

theorem Read.whole (h : Read Γ s) (e : ∀ i, A i = Set.univ) : Bill Γ s m A := by
  let v := fun i => (s i).initial (e i)
  exact Bill.free (fun i => (v i).answer) ((Word.bit Γ true).append
    (Word.append h.seeds (Node.Summand.Assembly.neutralImage (fun i => (s i).old) h.degree)))
    (fun i => (v i).sound)

theorem Bill.empty (e : ∀ i, A i = ∅) : Bill Γ s m A :=
  Bill.free (fun _ => none) (Word.bit Γ false) (fun i => (e i).symm)

end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
