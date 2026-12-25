module

public import Isomorphism.LogSquared.FrameRAM.LocalEmpty
public import Isomorphism.LogSquared.FrameRAM.NumberedSolver

@[expose] public section

/-! # Regular numbering of the passive factors after removing the labels -/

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
open DualAxis GI.Service
variable {r W u : ℕ} {v a : Node} {j : Trail v a}

structure Panel (v : Node) (r W u : ℕ) where
  stock : Inventory v.profile r W u
  positive : 0 < r
  faithful : Function.Injective v.passiveMap

namespace Panel
variable (p : Panel v r W u)

abbrev view := p.stock.recd.view (v := v) p.positive p.faithful

def last : CoverTable p.view.Z where
  rows := [p.stock.single.default]
  all x := List.mem_singleton.mpr (p.stock.single.uniq x)
  unique := List.nodup_singleton _

def order : RegularOrder p.view.family.T p.view.Z :=
  ⟨p.stock.sites,p.stock.old,p.last⟩

abbrev target := (p.view.numbered p.order).node
def ink : Letters p.target p.order.sites := ⟨p.stock.points,p.stock.tests⟩

theorem lastRank (x : p.view.Z) : Roster.rank p.last x = 0 :=
  congrArg Fin.val (Fin.eq_zero (Roster.position p.last x))

theorem atSite (j : Supported p.stock.recd.B) :
    p.stock.pool.get ⟨Roster.rank p.stock.sites j,by
      rw [Inventory.pool,List.length_map]
      exact (Roster.position p.stock.sites j).isLt⟩ = p.stock.back j := by
  unfold Inventory.pool
  simp only [List.get_eq_getElem,List.getElem_map]
  exact congrArg p.stock.back (Roster.retrieve p.stock.sites j)

end Panel
end Local

end Node

end GI.LogSquared.FrameRAM
end
