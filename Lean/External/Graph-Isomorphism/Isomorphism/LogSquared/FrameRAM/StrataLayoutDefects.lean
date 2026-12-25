module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutAssembly

@[expose] public section

/-! # Listing every kernel generator on the target permutation domain -/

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
namespace AssemblyRead
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}
variable (h : AssemblyRead Γ q)
include h

theorem axisList (j : ∀ i, (q i).d.I)
    (hj : Num Γ (fun i => Roster.rank (q i).d.sites (j i))) :
    PermList Γ (fun i => ((q i).d.labels (j i)).rows.map
      (fun x => (q i).play ((q i).spur (j i) x))) := by
  have s := (h.front.access (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ j hj).toRead.order
  exact Node.Summand.Assembly.over (X := fun i => (q i).d.A (j i)) (n := fun i => (q i).degree)
    (fun i => (q i).d.labels (j i)) (fun i x => (q i).play ((q i).spur (j i) x))
    s (fun n x hx => (h.lift n).atAxis (fun z => j z.1) x (hj.liftFin n) hx)

theorem defects : PermList Γ (fun i => (q i).axes.map (q i).play) := by
  have b := Node.Summand.Assembly.blocks (X := fun i => (q i).d.I) (n := fun i => (q i).degree)
    (fun i => (q i).d.sites) (fun i j => ((q i).d.labels j).rows.map
      (fun x => (q i).play ((q i).spur j x))) h.front.count
    (fun n j hj => (h.lift n).axisList j hj)
  apply Word.congr b
  intro i
  simp only [axes,List.map_flatMap,List.map_map,Function.comp_def]

end AssemblyRead
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
