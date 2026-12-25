module

public import Isomorphism.LogSquared.RawRAM.Question

@[expose] public section

/-! # The projected equation and the lift of its complete answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

variable {extra : ι → Bits} {k : ℕ}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine.TopOnly (preserves pulls)

namespace Pending

variable (p : Pending B k) (h : p.only)

def projected := GI.RAM.First.Quartic.Inflation.Affine.packet p.top.range.subtype (p.through h).job
def response (a : (p.through h).frame.Raw) := Solvable.reply p.top.range.subtype a

end Pending

variable {p : α → Pending B k} (data : Read Γ p extra) (only : ∀ i, (p i).only)
include data

theorem project : Word Γ (fun i => (p i).projected (only i)) :=
  (preserves data.data.leaf (fun i => (p i).top) data.data.header.top.degree
    data.data.images (fun i => (p i).through (only i))).write

theorem lift (a : ∀ i, ((p i).through (only i)).frame.Raw)
    (eq : ∀ i, (p i).a = ((p i).through (only i)).pull (a i))
    (h : Plays Γ (fun i => (p i).s) (fun i => (p i).response (only i) (a i))) :
    Plays Γ (fun i => (p i).s) (fun i => (p i).output) := by
  apply h.finish
  intro β g hw
  have ans := pulls (data.data.leaf.reindex g)
    (fun i => GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route.view (p (g i)).v (p (g i)).q (p (g i)).points)
    (fun i => (p (g i)).top) (data.data.header.top.degree.reindex g)
    (data.data.images.reindex g) (fun i => (p (g i)).through (only (g i)))
    (fun _ _ => rfl) (fun i => a (g i)) hw
  exact ans.congr fun i => congrArg (reply (p (g i)).q.frame) (eq (g i)).symm

end GI.LogSquared.Feedback.RawPlay
end
