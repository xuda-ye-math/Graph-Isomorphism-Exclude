module

public import Isomorphism.LogSquared.FrameRAM.LocalPanelAccess
public import Isomorphism.LogSquared.FrameRAM.LocalTranslate

@[expose] public section

/-! # Right translations from a list of factor labels -/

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
namespace Panel
variable {r W u : α → ℕ} {v : α → Node} {p : ∀ i, Panel (v i) (r i) (W i) (u i)}
variable (h : ListRead Γ (fun i => (p i).stock.pool))
include h

abbrev values (y : ∀ i, (v i).H) :=
  fun i => (p i).stock.code ((v i).passiveMap.rangeRestrict (y i))

set_option maxHeartbeats 550000 in
theorem moves (y : ∀ i, (v i).H)
    (hy : Word Γ (fun i => Codec.nat.list.put (values (p := p) y i))) :
    RegularOrder.Moves Γ (fun i => (p i).order) (fun i => (p i).view.job.incl (y i)) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    apply (Num.const (Γ.bindFin fun i => (p i).order.tail.rows.length) 0).congr
    intro z
    exact ((p z.1).lastRank _).symm
  let n := fun i => (p i).order.sites.rows.length
  let j : ∀ z : Σ i, Fin (n i), Supported (p z.1).stock.recd.B := RegularOrder.atIndex (fun i => (p i).order)
  let a := fun z : Σ i, Fin (n i) => ((p z.1).stock.back (j z)).space
  let g : ∀ z, (a z).G := fun z => ((p z.1).view.job.incl (y z.1)).1 (j z)
  have hg : Label (Γ.bindFin n) (a := a) g :=
    mapped (fun i => (p i).stock.sites.rows) (fun i j => Roster.rank ((p i).stock.old j)
      ((p i).stock.recd.action.factor j.val ((v i).passiveMap.rangeRestrict (y i)))) hy
  have d : Read (Γ.bindFin n) a := (get h (Δ := Γ.bindFin n) (e := Sigma.fst)
    ⟨some,fun _ _ => rfl⟩ j ((Num.finIndex Γ n).congr fun _ => (Roster.rank_at _ _).symm)).toRead
  exact d.regular g hg
end Panel
end Local

end Node

end GI.LogSquared.FrameRAM
end
