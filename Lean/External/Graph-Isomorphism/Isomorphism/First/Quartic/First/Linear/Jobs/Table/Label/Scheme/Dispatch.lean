module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Search

@[expose] public section

/-!
# Saved children for a profile expansion

Save the right child behind the exact optional tag and group data,
then visit the left child. The right child is resumed in the same mode.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace PieceData

variable {α : Type} {Γ : Context α} {F : α → FrameInfo} {x : ∀ i, Parcel (F i)}
open GI.RAM.First.Quartic.LabelScheme.Tree

variable {t tag : α → Bits}

theorem fixedDispatch (h : PieceData Γ x) (hm : ∀ i, (x i).M ≤ (F i).ρ.atPoints (x i).A)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : Word Γ t) (hp : Word Γ tag) (e : α → WorkItem) :
    Word Γ (fun i => dispatch WorkItem.system (e i) (t i)
      ((x i).fixedFork (hm i) (ha i) (tag i))) := by
  let b := fun i => (x i).fixedCut (ha i)
  have hb : SetWord Γ (fun i => (b i).part) := SetWord.half h.seen.points.degree h.active ha
  have hs : ∀ i, Preserves (F i).ρ (x i).M (b i).part :=
    fun i => preserves_of_fixed ((hm i).trans ((F i).ρ.atPoints_anti (b i).sub))
  have l := h.low (b := b) hb hs
  have r := h.high (b := b) hb hs
  have q := h.groupTag (b := b) hb
  exact visit_word (l.key true) (save_word 0 (hp.append q) (r.key true) ht)

theorem localDispatch (h : PieceData Γ x) (hc : ∀ i, (x i).occupied.card ≤ 1)
    (hw : ∀ i, ¬(x i).A.card ≤ (F i).threshold)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : Word Γ t) (e : α → WorkItem) :
    Word Γ (fun i => dispatch WorkItem.system (e i) (t i)
      ((x i).localFork (hc i) (ha i) (hw i))) := by
  obtain ⟨y,hp⟩ := h.localSearch hc hw
  exact y.fixedDispatch (fun i => (x i).locked (hc i) (hw i)) ha ht hp e

theorem pointDispatch (h : PieceData Γ x) (hc : ∀ i, (x i).occupied.card ≤ 1)
    (hw : ∀ i, (x i).A.card ≤ (F i).threshold)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : Word Γ t) (e : α → WorkItem) :
    Word Γ (fun i => dispatch WorkItem.system (e i) (t i) ((x i).pointFork (ha i))) := by
  obtain ⟨y,hp,hb⟩ := h.pointSearch hc ha hw
  let b := fun i => (x i).fixedCut (ha i)
  have hs : ∀ i, Preserves (F i).ρ ((x i).pointPart (ha i)).M (b i).part :=
    fun _ => inf_le_right
  have l := y.low (x := fun i => (x i).pointPart (ha i)) (b := b) hb hs
  have r := y.high (x := fun i => (x i).pointPart (ha i)) (b := b) hb hs
  have q := y.groupTag (x := fun i => (x i).pointPart (ha i)) (b := b) hb
  exact visit_word (l.key false) (save_word 0 (hp.append q) (r.key false) ht)

theorem clusterDispatch (h : PieceData Γ x) (hc : ∀ i, 2 ≤ (x i).occupied.card)
    (ht : Word Γ t) (e : α → WorkItem) :
    Word Γ (fun i => dispatch WorkItem.system (e i) (t i) ((x i).clusterFork (hc i))) := by
  obtain ⟨y,hp,hb⟩ := h.clusterSearch hc
  let b := fun i => ((x i).clusterCut (hc i)).lift (F i).P
  have hs := fun i => ((x i).clusterCut (hc i)).stable_lift (F i).P (x i).z.domain.stable
  have l := y.low (x := fun i => (x i).clusterPart (hc i)) (b := b) hb hs
  have r := y.high (x := fun i => (x i).clusterPart (hc i)) (b := b) hb hs
  have q := y.groupTag (x := fun i => (x i).clusterPart (hc i)) (b := b) hb
  exact visit_word (l.key false) (save_word 0 (hp.append q) (r.key false) ht)

end PieceData

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

