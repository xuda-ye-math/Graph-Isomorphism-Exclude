module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.View
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Branch
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# The top action on every leaf generator

Decode the first of the two paired permutations, then read its unique
wreath position. Generator transfer along the faithful original cover
computes the top image without choosing a new quotient numbering.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine (Data Slot)

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    {v : α → Site} {q : ∀ a, Leaf (v a) k}

variable (d : Given Γ (fun i => (v i).x))
    (degree : Num Γ (fun i => (v i).x.F.degree))
    (images : PermList Γ (fun i => (v i).x.j.cover.generators.map (v i).x.F.top))
    (hv : Visible Γ v)
    (h : Data Γ (M := fun a => (q a).frame) (fun a => Jobs.cover (q a).frame)
      (fun a => (q a).job))
    (he : ∀ a, (q a).frame.points = (v a).e.frame.points)

include h he

include d in
set_option maxHeartbeats 1050000 in
theorem first_from :
    PermList Γ (fun a => (q a).frame.gens.map
      (((v a).x.j.cover.group.subtype).comp (task (v a) (q a)).first)) := by
  let t := fun a => (v a).x.j.single (v a).x.hd
  let j := fun a => Entry.position (v a).x.j (v a).x.hd
  have hs : Slot Γ t j := ⟨d.size,Num.const Γ 1,Num.const Γ 0⟩
  let ρ := fun a => (ambient (v a)).comp (q a).source.embed
  let l := fun a => (q a).frame.gens
  let k' := fun a => (l a).length
  have hw : PermList Γ (fun a => (l a).map (ρ a)) := by
    apply Word.congr h.perms
    exact fun a => cover_list (ordered (v a) (q a) (he a)) (l a)
  have hy := Atom.Probe.entries (l := l) (n := fun a => (t a).points + (t a).points)
    (f := fun a => ⇑(ρ a)) hw (hs.points.add hs.points)
  have hl := (hs.lift k').entries (fun z => ((q z.1).source.embed
    ((l z.1).get z.2)).val) hy
  exact Atom.Probe.mapTables (l := l)
    (fun a => ⇑(((v a).x.j.cover.group.subtype).comp (task (v a) (q a)).first))
    h.count hl.1

include d degree images in
theorem tops_from :
    PermList Γ (fun a => (q a).frame.gens.map ((task (v a) (q a)).top (v a).x.F)) := by
  let l := fun a => (q a).frame.gens.map (task (v a) (q a)).first
  have hl : PermList Γ (fun a => (l a).map (v a).x.j.cover.group.subtype) := by
    apply Word.congr (first_from d h he)
    intro a
    simp only [l,List.map_map]
    rfl
  have hw := Atom.Lift.transfer (fun a => (v a).x.j.cover.group.subtype)
    (fun a => (v a).x.F.top) (fun a => (v a).x.j.cover.group.subtype_injective)
    (fun a => (v a).x.j.cover.generators) l (fun a => (v a).x.j.cover.generated)
    d.size degree d.generators images hl
  apply Word.congr hw
  intro a
  simp only [l,List.map_map]
  rfl

include hv

set_option maxHeartbeats 1050000 in
theorem first :
    PermList Γ (fun a => (q a).frame.gens.map
      (((v a).x.j.cover.group.subtype).comp (task (v a) (q a)).first)) :=
  first_from hv.data h he

theorem tops :
    PermList Γ (fun a => (q a).frame.gens.map ((task (v a) (q a)).top (v a).x.F)) :=
  tops_from hv.data hv.topDegree hv.top h he

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
