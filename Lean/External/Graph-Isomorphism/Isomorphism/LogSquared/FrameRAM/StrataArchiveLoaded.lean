module

public import Isomorphism.LogSquared.FrameRAM.StrataArchiveEntry

@[expose] public section

/-! # Addressing the inherited spaces on the replacement root -/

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
namespace Archive
variable {α : Type} {Γ : Formula.Context α} {b : α → Archive}

namespace Decoded
variable (h : Decoded Γ b)
include h

theorem label (j : ∀ i, Fin (b i).shape.front.sites.rows.length)
    (hj : Num Γ (fun i => (j i).val)) (x : ∀ i, (b i).node.Universe)
    (hx : Scan.Table Γ (fun i => (b i).layout.model.perm (x i))) :
    Num Γ (fun i => Roster.rank ((b i).inventory.labels
      ((b i).shape.front.sites.rows.get (j i)))
        ((x i).1 ((b i).shape.front.sites.rows.get (j i)))) := by
  let k := fun i => (b i).shape.front.sites.rows.get (j i)
  have r : Num Γ (fun i => Roster.rank (b i).shape.front.sites (k i)) :=
    hj.congr fun i => (Roster.rank_at _ (j i)).symm
  have t := Numbered.tablesFromMarks h.marks
  have one := t.identity (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ k r
  apply (h.order.atIdentity x hx k r one).congr
  intro i
  exact congrArg (fun s => Roster.rank s ((x i).1 (k i))) ((b i).active (k i)).symm

theorem passive (x : ∀ i, (b i).node.Universe)
    (hg : ∀ i, (x i).2 ∈ (b i).node.passiveImage)
    (hx : Scan.Table Γ (fun i => (b i).layout.model.perm (x i))) :
    Word Γ (fun i => Codec.nat.list.put ((b i).inventory.code ⟨(x i).2,hg i⟩)) := by
  choose y hy q using fun i => (b i).passive ⟨(x i).2,hg i⟩
  apply (extract (d := fun i => (b i).shape.back) (a := fun i => (b i).shape.front)
    h.keys h.order (fun i => (b i).shape.sorted) x y hy hx).congr
  exact fun i => congrArg Codec.nat.list.put (q i).symm

theorem loaded : Local.Loaded Γ (v := fun i => (b i).node)
    (fun i => (b i).ledger.order) (fun i => (b i).ledger.model)
    (r := fun i => (b i).rate.r) (W := fun i => (b i).rate.W) (u := fun i => (b i).rate.u)
    (fun i => (b i).inventory) := by
  refine ⟨h.first.atIndex,?_,h.last,?_⟩
  · intro β Δ e k
    exact (h.pull k).label
  intro β Δ e k
  exact (h.pull k).passive

theorem exhibit {F : α → Page → Prop} (a : ∀ i, F i (b i).page)
    (s : Allowance Γ (fun i => (b i).rate.r) (fun i => (b i).rate.W)) :
    Exhibit Γ (controls (F := F) (fun i => (b i).page) a) (fun i => (b i).inventory) :=
  ⟨h.visible,GI.RAM.Quartic.Aligned.Common.Fields.frame_word h.save,s,h.loaded,fun i => (b i).price⟩
end Decoded
end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
