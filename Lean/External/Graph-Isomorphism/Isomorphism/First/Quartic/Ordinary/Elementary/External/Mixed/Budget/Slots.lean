module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Rows

@[expose] public section

/-!
# Locating the two physical tests of a batch position

A local position has a rank in the parent list. Its prefix index tests
outer fixation, whereas the anchor in the suffix tests simultaneous
fixation of the outer position and the base coordinate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Position.BudgetTest

open GI.Position.Equalizer GI.Position.WreathAction
open GI.RAM.QuarticProjection.Listed

variable (c : Batch)

def embed : Fin c.panel.n ↪ Fin c.x.N.degree where
  toFun j := (board c.x.a).rank (c.panel.slot j).val
  inj' _ _ e := c.panel.slot.injective (Subtype.ext ((board c.x.a).rank.injective e))

theorem outside (j : Fin c.panel.n) :
    (board c.x.a).slot (embed c j) = (c.panel.slot j).val :=
  (board c.x.a).rank.symm_apply_apply _

abbrev first (j : Fin c.panel.n) := Fin.castAdd c.x.B.b (embed c j)
abbrev second (j : Fin c.panel.n) :=
  Fin.natAdd c.x.N.degree (c.x.B.v (c.x.N.R.domain.anchor (c.panel.slot j).val))

theorem outer (g : c.eligible) (j : Fin c.panel.n) :
    (c.perm g (first c j)).val = (first c j).val ↔
      (c.testMap g).outer (c.panel.slot j) = c.panel.slot j := by
  let d := c.x.N.R.positionsDomain
  let a := c.x.N.A.action
  have u := EqualizerRAM.left d c.x.N.R.domain c.x.B.v g.val (embed c j)
  change (c.x.amb g.val (first c j)).val = (embed c j).val ↔ _
  rw [show c.x.amb g.val (first c j) = _ from u]
  change (Ordered.outer a d g.val (embed c j)).val = (embed c j).val ↔ _
  rw [Fin.val_inj,← (Ordered.slot d).injective.eq_iff,Ordered.outer_apply,
    show Ordered.slot d (embed c j) = _ from outside c j]
  erw [Subtype.ext_iff]
  rfl

theorem idle (g : c.eligible) (j : Fin c.panel.n) :
    ((c.perm g)⁻¹ (second c j)).val = (second c j).val ↔
      (c.testMap g).outer (c.panel.slot j) = c.panel.slot j ∧
      (c.testMap g).base (c.panel.slot j) = 1 := by
  let R := c.x.N.R.domain
  let x := (c.panel.slot j).val
  let p := R.anchor x
  have u := EqualizerRAM.inverse c.x.N.R.positionsDomain R c.x.B.v g.val p
  rw [show (c.perm g)⁻¹ (second c j) = _ from u]
  unfold second
  rw [Fin.val_inj,(Fin.natAdd_injective _ _).eq_iff,c.x.B.v.injective.eq_iff]
  change g.val ∈ R.action.stabilizer (R.anchor x) ↔ _
  rw [← R.exact]
  change g.val ∈ WreathAction.idle c.x.N.A.action x ↔ _
  rw [idle_iff]
  erw [Subtype.ext_iff]
  rfl

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

theorem slots (h : Surface Γ b) : EqualizerRAM.Slots Γ (fun i => embed (b i)) := by
  refine EqualizerRAM.Slots.ofWord h.visible.degree ?_
  apply (listed (a := fun i => (b i).x.a) h.shown).congr
  intro i
  change Codec.nat.list.put ((b i).panel.d.points.map _) = _
  rw [← Ordered.listing]
  erw [List.map_map]
  rfl

theorem address (h : Surface Γ b)
    (j : ∀ i, Fin (b i).panel.n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (second (b i) (j i)).val) := by
  have atMark := EqualizerRAM.read (fun i => (b i).x.N.R.positionsDomain)
    (fun i => (b i).x.N.R.domain) (fun i => (b i).x.B.v) (fun i => embed (b i) (j i))
    ((slots h).image (j := j) hj) h.visible.exposed.marks
  apply (h.visible.degree.add atMark).congr
  intro i
  dsimp only [EqualizerRAM.mark]
  rw [show Ordered.slot (b i).x.N.R.positionsDomain (embed (b i) (j i)) = _ from outside _ _]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget
