module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Address
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Slots
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route

@[expose] public section

/-!
# The orbital transporters on the moving positions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme

open GI.Vector.Coordinates.Decompose.Effective OrbitScan

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem moving (a : ∀ i, ((z i).atom (r i)).Small) (ha : Active Γ z (fun i => (a i).val)) :
    Moves Γ (fun i => (z i).rowAct (r i)) (fun i => ((z i).atom (r i)).split.moving)
      (fun i => ((z i).atom (r i)).smallList) a := by
  intro β Δ e inc g hg
  have w := h.weaken inc
  have m := w.shown.layers.activePerm (fun i => (a (e i)).val) (ha.weaken inc)
    (fun i => (g i).val⁻¹) (Word.congr (hg.inv w.shown.data.degree) fun i =>
      congrArg (Codec.permutation _).put (map_inv _ _).symm)
  have k := w.toSmall (fun i => ((z (e i)).atom (r (e i))).split.moving (g i)⁻¹ (a (e i))) m
  exact Spectral.At.congr k fun i => by rw [RightAction.ofPerm_act,map_inv]

theorem transports
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (a : ∀ i, ((z i).atom (r i)).Small) (ha : Active Γ z (fun i => (a i).val)) :
    Active Γ z (fun i => (((z i).atom (r i)).representative (a i)).val) ∧
      Scan.Table Γ (fun i => (z i).rowAct (r i) (((z i).atom (r i)).orbit.transport (a i))) := by
  let t := fun i => (z i).atom (r i)
  let u := fun i => (z i).rowAct (r i)
  let p := fun i => (t i).split.moving
  have ord : ∀ i, Listing (t i).smallList :=
    fun i => ⟨(t i).split.smallList_nodup _,(t i).smallList_full⟩
  have b := OrbitScan.anchor (π := p) (a := a) (u := u) (h.moving a ha) ord
    h.shown.data.degree h.small.count (fun i => (t i).gens) s
  exact ⟨Active.make (h.small.get b),OrbitScan.transport (π := p) (a := a) (u := u) (h.moving a ha) ord
    h.shown.data.degree h.small.count (fun i => (t i).gens) s⟩

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
