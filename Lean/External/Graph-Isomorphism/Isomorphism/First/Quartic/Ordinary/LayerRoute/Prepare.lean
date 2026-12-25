module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Top
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Screen
public import GIMachine.Quartic.Affine.TopOnly.Clip

@[expose] public section

/-!
# Preparing both possible questions

The screen tag, top test and top images are computed on the original
packet. Reindexing the context for either branch does not add data.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine (Data)
open GI.RAM.First.Quartic.Inflation.Affine.TopOnly (Tests Pulls)
open GI.RAM.First.Quartic.Inflation.Affine.Probe (Computes)
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    {v : α → Site} {q : ∀ a, Leaf (v a) k}

abbrev top (v : Site) (q : Leaf v k) := (task v q).top v.x.F

structure LeafData (Γ : Formula.Context α) (v : α → Site) (q : ∀ a, Leaf (v a) k) : Prop where
  order : ∀ a, (q a).frame.points = (v a).e.frame.points
  measure : Num Γ (fun a => (v a).x.m)
  degree : Num Γ (fun a => (v a).x.F.degree)
  leaf : Data Γ (M := fun a => (q a).frame) (fun a => Jobs.cover (q a).frame)
    (fun a => (q a).job)
  images : PermList Γ (fun a => (q a).frame.gens.map (top (v a) (q a)))
  packet : Word Γ (fun a => Jobs.affineData (task (v a) (q a)) (v a).x.F)
  screened : Word Γ (fun a => summary (Jobs.cover (q a).frame)
    (task (v a) (q a)).screen.out)
  test : Num Γ (fun a => bit ((task (v a) (q a)).topOnly (v a).x.F))

theorem LeafData.reindex (h : LeafData Γ v q) {β : Type} (e : β → α) :
    LeafData (Γ.reindex e) (fun z => v (e z)) (fun z => q (e z)) :=
  ⟨fun z => h.order (e z),h.measure.reindex e,h.degree.reindex e,h.leaf.reindex e,
    h.images.reindex e,h.packet.reindex e,h.screened.reindex e,h.test.reindex e⟩

set_option maxHeartbeats 700000 in
theorem prepare (probe : Computes) (test : Tests) (hv : Visible Γ v)
    (hw : Word Γ (fun a => GI.RAM.First.Quartic.Inflation.Affine.packet (Jobs.cover (q a).frame) (q a).job))
    (he : ∀ a, (q a).frame.points = (v a).e.frame.points) :
    LeafData Γ v q := by
  have h := Data.read (M := fun a => (q a).frame) (u := fun a => Jobs.cover (q a).frame)
    (x := fun a => (q a).job) hw
  let D := fun a => view (v a) (q a) (he a)
  have ht := tops hv h he
  refine ⟨he,hv.data.measure,hv.topDegree,h,ht,?_,?_,?_⟩
  · have ha : PermList Γ (fun a => (q a).frame.gens.map
        ((Jobs.cover (v a).e.frame).comp (q a).source.embed)) := by
      apply Word.congr h.perms
      intro a
      dsimp only
      rw [compatible (v a) (q a) (he a)]
    have h₁ := (Fields.frame_word hv.data.frame).append (Fields.frame_word hv.lower)
    have h₂ := (h₁.append (Fields.frame_word hv.upper)).append (Fields.frame_word hv.pair)
    have h₃ := (h₂.append (Fields.frame_word hv.job)).append (Fields.frame_word hw)
    exact (h₃.append (Fields.frame_word ha)).append (Fields.frame_word ht)
  · exact screen h D (fun a => (q a).simple) probe (hv.scale.mul hv.size)
  · apply (test h D (fun a => top (v a) (q a)) hv.topDegree ht).congr
    intro a
    exact congrArg bit (propext ((task (v a) (q a)).topOnly_iff (v a).x.F).symm)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
