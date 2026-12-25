module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossStationary
public import Isomorphism.LogSquared.FrameRAM.LocalResidual

@[expose] public section

/-! # Reading the correlated passive component of each gate element -/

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
variable (c : Cross)

abbrev rearValues (y : c.rear.P) := addresses c.rear.order (c.rear.place y)

theorem rear_append (x : c.group) :
    c.rearValues (c.pool.rangeRestrict x) =
      c.b.code (c.pass x.val) ++ c.stationary.codes ((c.pool x).2) :=
  c.previous.codes_merge c.stationary
    (fun i => c.background.factor i (c.pool.rangeRestrict x))

variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h

theorem stationaryCodes (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).v.act (x i).val)) :
    Word Γ (fun i => Codec.nat.list.put
      ((z i).stationary.codes (((z i).pool (x i)).2))) := by
  let n := fun i => (z i).stationary.sites.rows.length
  let f := fun i j => Roster.rank ((z i).stationary.labels j) (((z i).pool (x i)).2 j.val)
  have a : Num Γ n := h.filter.count
  apply addressWord (fun i => (z i).stationary.sites.rows) f a
  let u := fun b : Σ i, Fin (n i) => (z b.1).stationary.sites.rows.get b.2
  have r := (h.lift n).filter.rank u (numbered (Γ := Γ) (fun i => (z i).stationary.sites))
  exact (h.lift n).fixed (j := fun b => (u b).val) r (fun b => x b.1) (hx.liftFin n)

theorem rearCodes (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).v.act (x i).val)) :
    Word Γ (fun i => Codec.nat.list.put ((z i).rearValues ((z i).pool.rangeRestrict (x i)))) := by
  have a : Word Γ (fun i => Codec.nat.list.put ((z i).b.code ((z i).pass (x i).val))) := by
    exact h.loaded.value (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (x i).val) hx
  exact (appendCodes a (h.stationaryCodes x hx)).congr fun i =>
    congrArg Codec.nat.list.put ((z i).rear_append (x i)).symm
end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
