module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossRear

@[expose] public section

/-! # Filtering the stationary outputs by positive inherited width -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata ListedPair.Strata.Layout

theorem kept (c : Cross) (j : c.I) :
    j ∈ Set.range c.forget ↔ 0 < (c.localAt j).quiet.width :=
  ⟨by rintro ⟨i,rfl⟩; exact i.property,fun e => ⟨⟨j,e⟩,rfl⟩⟩

variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h

theorem filter : Subtable.Read Γ (fun i => (z i).forget) (fun i => (z i).sites)
    (fun _ => Subtype.val_injective) := by
  apply Subtable.read _ _ h.entry.count
  let n := fun i => (z i).sites.rows.length
  let j := fun a : Σ i, Fin (n i) => (z a.1).sites.rows.get a.2
  have u := ((h.lift n).parts (j := j) (numbered (Γ := Γ) (fun i => (z i).sites))).quiet
  apply ((Num.const _ 0).iteLt u.toRead.width (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  rw [kept]
  split
  · exact (bit_true ‹_›).symm
  exact (bit_false ‹_›).symm

theorem stationaryRead : ListRead Γ (fun i => (z i).stationary.pool) := by
  have a : Num Γ (fun i => (z i).stationary.sites.rows.length) := h.filter.count
  refine ⟨a.congr (fun i => (List.length_map _).symm),?_⟩
  intro β Δ e inc j hj
  let k := fun i => (j i).cast (List.length_map (z (e i)).stationary.atSite)
  let v := fun i => (z (e i)).stationary.sites.rows.get (k i)
  have f := h.pull inc
  have u := f.filter.rank v (hj.congr fun i => (Roster.rank_at _ (k i)).symm)
  apply Tape.byTable (a := fun i => (z (e i)).stationary.atSite (v i))
    ((f.parts (j := fun i => (v i).val) u).quiet)
  intro i
  simp only [PassiveList.pool,List.get_eq_getElem,List.getElem_map]
  rfl

theorem rearRead : Rear.Read Γ (fun i => (z i).rear) := by
  apply Layout.rearRead
  have u := Tape.concat h.loaded.pool h.stationaryRead
  exact Eq.mp (congrArg (ListRead Γ) (funext fun i => (z i).rear_pool.symm)) u

end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
