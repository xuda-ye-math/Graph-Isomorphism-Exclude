module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCase

@[expose] public section

/-! # Form the two lines in prime coordinates -/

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
open GI.LogSquared.Coordinates GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Correction
namespace VectorCase
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {v : ∀ i, VectorCase (s i)}
theorem present (hs : Session.Read Γ s)
    (hd : Plane.Read Γ (fun i => (v i).d))
    (l : Word Γ (fun i => (v i).d.put (v i).x))
    (r : Word Γ (fun i => (v i).d.put (v i).y))
    (act : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (g : ∀ i, (s (e i)).G) (x : ∀ i, (v (e i)).d.V),
        Scan.Table Δ (fun i => (s (e i)).old (g i)) →
        Word Δ (fun i => (v (e i)).d.put (x i)) →
        Word Δ (fun i => (v (e i)).d.put ((v (e i)).ρ.act (g i) (x i)))) :
    Read Γ v := by
  refine ⟨⟨hs,?_,?_,?_⟩,l,r⟩
  · exact hd.generate _ (fun i => [(v i).x]) (fun _ => rfl) (Elimination.singleton l)
  · exact hd.generate _ (fun i => [(v i).y]) (fun _ => rfl) (Elimination.singleton r)
  exact fun inc g x hg hx => act inc g x hg hx
end VectorCase
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
