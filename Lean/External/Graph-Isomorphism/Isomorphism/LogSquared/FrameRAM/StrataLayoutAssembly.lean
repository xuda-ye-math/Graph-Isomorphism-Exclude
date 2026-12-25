module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSingle
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyAxes

@[expose] public section

/-! # Readable sections and their independent kernel corrections -/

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
namespace Board
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}

structure AssemblyRead (Γ : Formula.Context α) (q : α → Board) : Prop extends Read Γ q where
  adjust : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (q (e i)).d.I, Num Δ (fun i => Roster.rank (q (e i)).d.sites (j i)) →
    ∀ x : ∀ i, (q (e i)).d.A (j i),
    Num Δ (fun i => Roster.rank ((q (e i)).d.labels (j i)) (x i)) →
    Num Δ (fun i => Roster.rank ((q (e i)).d.labels (j i)) ((q (e i)).adjust (j i) (x i)))

namespace AssemblyRead
variable (h : AssemblyRead Γ q)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    AssemblyRead Δ (fun i => q (e i)) := by
  refine ⟨h.toRead.pull k,?_⟩
  intro γ Ξ f r
  exact h.adjust (Loaded.extend k r)

theorem lift (n : α → ℕ) : AssemblyRead (Γ.bindFin n) (fun z => q z.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem atAxis (j : ∀ i, (q i).d.I) (x : ∀ i, (q i).d.A (j i))
    (hj : Num Γ (fun i => Roster.rank (q i).d.sites (j i)))
    (hx : Num Γ (fun i => Roster.rank ((q i).d.labels (j i)) (x i))) :
    Scan.Table Γ (fun i => (q i).play ((q i).spur (j i) (x i))) :=
  layout h.toRead (h.toRead.single j (fun i => (q i).adjust (j i) (x i)) hj
    (h.adjust (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ j hj x hx))

end AssemblyRead
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
