module

public import Isomorphism.LogSquared.FrameRAM.TrailLift
public import Isomorphism.LogSquared.FrameRAM.TrailExpand

@[expose] public section

/-! # Masked operations on the restricted product -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

variable {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
include ok

theorem cutsLocal : Model.Cuts Γ p (fun i => (j i).rows (L i)) := by
  intro β Δ e inc C h g hg
  have z : Mask Δ (r ∘ e) (fun i => (L (e i)).order) (fun i => (C i).image (j (e i)).site) :=
    (u.pull inc).expand C h
  have w : Scan.Table Δ (fun i => (L (e i)).model.perm ((j (e i)).pad (g i))) :=
    Word.congr hg fun i => sameCode (j (e i)).degree (ok (e i) (g i))
  apply Word.congr (u.cuts inc (fun i => (C i).image (j (e i)).site) z
    (fun i => (j (e i)).pad (g i)) w)
  intro i
  have he := sameCode (j (e i)).degree (ok (e i)
    (Model.clip (v := a (e i)) (C i) (g i)))
  rw [clip] at he
  exact he.symm
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
