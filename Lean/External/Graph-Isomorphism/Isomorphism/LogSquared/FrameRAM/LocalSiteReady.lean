module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteDecomposition

@[expose] public section

/-! # Charging precisely the observed paired and passive actions -/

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
namespace Inventory
variable (b : Inventory v.profile r W u) (i : v.v.P.I)
variable (main : CFSG) (cv : CoverFacts) (hr : highThreshold ≤ r)

open GI.RadicalFree GI.Linear GI.Abelian.Heavy.Normalizer

theorem positive (h : highThreshold ≤ r) : 0 < r :=
  (three_rates (a := normalCost) (b := lettersCost) (c := scanCost) h).1

theorem centerSlot {s : Profile} (a : Inventory s r W u) (j : s.P.I) :
    (a.front j).space.act.ker ≤ Subgroup.center (a.front j).space.G :=
  (a.recd.atlas.slots j).central

def ready : ReadySlot (v.labels i).range v.p r (b.front i).space.width
    (Nat.card (b.front i).space.act.ker) where
  G := (b.imageSpace i).G
  projection := (b.graded i).τ.rangeRestrict
  onto := (b.graded i).τ.rangeRestrict_surjective
  stripped := by
    let _ := v.prime
    let _ : CharP (b.front i).space.F v.p := b.charSlot i
    exact (projected_strip (v.labels i) (b.front i).space.act (b.graded i)
      (b.centerSlot i)).some
  fixed := (b.decompose i main cv hr).fixed main (positive hr)
  J := (b.decompose i main cv hr).I
  T := (b.decompose i main cv hr).k.T
  site := (b.decompose i main cv hr).site
  account := (b.decompose i main cv hr).account main (positive hr)
  price := rfl

end Inventory
end Local

end Node

end GI.LogSquared.FrameRAM
end
