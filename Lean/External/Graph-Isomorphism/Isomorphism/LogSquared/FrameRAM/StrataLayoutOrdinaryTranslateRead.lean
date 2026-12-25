module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryTranslate

@[expose] public section

/-! # Use the returned representative to read the transformed target -/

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
open Blocks.Sections

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

variable (r : Read Γ d)
include r

theorem Read.translate (K : ∀ i, Subgroup (s i).G) (l : ∀ i, Seeds (K i))
    (g : ∀ i, (s i).G) (hg : Scan.Table Γ (fun i => (s i).old (g i)))
    (k : Session.Read Γ (fun i => (s i).restrict (K i) (l i))) :
    Read Γ (s := fun i => (s i).restrict (K i) (l i))
      (fun i => (d i).translate (K i) (l i) (g i)) := by
  have inv : Scan.Table Γ (fun i => (s i).old (g i)⁻¹) :=
    Word.congr (hg.inv r.src.degree) fun i =>
      congrArg (Codec.permutation _).put (map_inv (s i).old (g i)).symm
  refine ⟨k,r.left,r.right.push (fun i => ((d i).ρ.act (g i)⁻¹).toLinearMap)
    (r.linear (fun i => (g i)⁻¹) inv),?_⟩
  intro β Δ e inc v x hv hx
  exact r.move inc (fun i => (v i).val) x hv hx

theorem Read.after (c : ∀ i, GeneratorCoset (s i).G)
    (hc : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (k : Session.Read Γ (fun i => (s i).tail (c i))) :
    Read Γ (s := fun i => (s i).tail (c i)) (fun i => (d i).after (c i)) :=
  r.translate (fun i => Tail.group (c i)) (fun i => Bands.Data.tailSeeds (c i))
    (fun i => (c i).rep) hc k

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
