module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMatrices
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySection
public import Isomorphism.LogSquared.FrameRAM.PlaneHomotheties

@[expose] public section

/-! # Field-linear composition factors from scalar and generator matrices -/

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
namespace Ordinary

variable {s : Session} (t : Ordinary s)

abbrev liftAt (g : s.G) := (t.ρ.act g).restrictScalars (ZMod s.p)
def matrices : Moves s.p where
  V := t.d.V
  n := t.d.n
  b := t.d.c
  steps := t.d.units ++ s.seeds.entries.map t.liftAt

variable (j : ℕ)
def component : t.d.Flat where
  U := t.d.enlarge (t.matrices.term j)
    (fun e he => (t.matrices.series j).kept e (List.mem_append_left _ he))
  rows := (t.matrices.series j).rows
  spans := (t.matrices.series j).spans

theorem retained : t.Stable (t.component j) := by
  have h : listGroup s.seeds.entries ≤ t.cover.spaces.stabilizer (t.component j).U := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    apply Submodule.restrictScalars_injective (ZMod s.p) t.d.F t.d.V
    exact (t.matrices.series j).kept (t.liftAt g)
      (List.mem_append_right _ (List.mem_map_of_mem hg))
  exact fun g => h (s.seeds.top.ge (Subgroup.mem_top g))

theorem upward : (t.component j).U ≤ (t.component (j+1)).U := t.matrices.nested j
theorem exhausted : (t.component t.d.n).U = ⊤ :=
  Submodule.restrictScalars_injective (ZMod s.p) t.d.F t.d.V t.matrices.top
theorem empty : (t.component 0).U = ⊥ := rfl

theorem gap_simple (X : t.d.sub) (stable : t.cover.Stable X)
    (l : (t.component j).U ≤ X) (r : X ≤ (t.component (j+1)).U) :
    X = (t.component j).U ∨ X = (t.component (j+1)).U := by
  have k : t.matrices.Keeps (X.restrictScalars (ZMod s.p)) := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact t.d.unit_stable X e h
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
    exact congrArg (fun W : t.d.sub => W.restrictScalars (ZMod s.p)) (stable g)
  have m := t.matrices.interval j (X.restrictScalars (ZMod s.p)) k l r
  have hi := Submodule.restrictScalars_injective (ZMod s.p) t.d.F t.d.V
  exact m.imp (fun e => hi e) (fun e => hi e)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
