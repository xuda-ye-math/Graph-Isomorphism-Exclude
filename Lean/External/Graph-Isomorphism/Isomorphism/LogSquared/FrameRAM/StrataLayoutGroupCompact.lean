module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupRead
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyCompress

@[expose] public section

/-! # Short generators for a displayed subgroup -/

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
open Blocks.Sections
namespace Session
variable {G : Type} [Group G] {n : ℕ} (f : G →* Perm n) (hf : Function.Injective f)
    (H : Subgroup G) (l : List G) (e : listGroup l = H)
open Node.Summand.Assembly

theorem members : (asMembers H l e).map (f.comp H.subtype) = l.map f := by
  have he : (asMembers H l e).map H.subtype = l := by
    rw [asMembers,List.map_map]
    exact (List.attach_map_val (l := l) (f := id)).trans (List.map_id _)
  exact (List.map_map (f := H.subtype) (g := f)).symm.trans (congrArg (List.map f) he)

def compact := shorten (f.comp H.subtype) (hf.comp H.subtype_injective)
  (asMembers H l e) (asMembers_generated _ _ _)

theorem compact_word :
    (compact f hf H l e).entries.map (f.comp H.subtype) = compressGenerators (l.map f) :=
  (compact_map _ _ _ _).trans (congrArg compressGenerators (members f H l e))

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}

theorem Read.compact (r : Read Γ s) (U : ∀ i, Subgroup (s i).G)
    (z : ∀ i, List (s i).G) (hz : ∀ i, listGroup (z i) = U i)
    (w : PermList Γ (fun i => (z i).map (s i).old)) :
    Read Γ (fun i => (s i).restrict (U i) (compact (s i).old (s i).faithful (U i) (z i) (hz i))) := by
  apply r.restrict
  apply Word.congr (w.compressed r.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put (compact_word (s i).old (s i).faithful (U i) (z i) (hz i)).symm
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
