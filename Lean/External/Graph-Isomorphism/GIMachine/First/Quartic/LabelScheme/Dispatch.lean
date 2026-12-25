module

public import GIMachine.First.Quartic.LabelScheme.Refinements

@[expose] public section

/-!
# Dispatching a split

Both cuts use the same name operations. Each entry into a fixed split
marks both child keys as fixed, while a cluster split returns to the
test on the number of occupied clusters.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Visible

open GI.Tables GI.Tables.Label Formula Image First.Labels

variable {α : Type} {Γ : Context α} {F : α → Basis} {x : ∀ i, Piece (F i)}
open GI.RAM.First.Quartic.LabelScheme.Tree

variable {t tag : α → Bits}

theorem fixedDispatch (h : Visible Γ x) (hm : ∀ i, (x i).M ≤ (F i).ρ.atPoints (x i).A)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : Word Γ t) (hp : Word Γ tag) (e : α → Job) :
    Word Γ (fun i => dispatch Job.system (e i) (t i)
      ((x i).fixedFork (hm i) (ha i) (tag i))) := by
  let b := fun i => (x i).fixedCut (ha i)
  have hb : SetWord Γ (fun i => (b i).part) := SetWord.half h.seen.points.degree h.active ha
  have hs : ∀ i, Preserves (F i).ρ (x i).M (b i).part :=
    fun i => preserves_of_fixed ((hm i).trans ((F i).ρ.atPoints_anti (b i).sub))
  have l := h.low (b := b) hb hs
  have r := h.high (b := b) hb hs
  have q := h.groupTag (b := b) hb
  exact visit_word (l.key true) (save_word 0 (hp.append q) (r.key true) ht)

theorem localDispatch (h : Visible Γ x) (hc : ∀ i, (x i).occupied.card ≤ 1)
    (ha : ∀ i, 2 ≤ (x i).A.card) (ht : Word Γ t) (e : α → Job) :
    Word Γ (fun i => dispatch Job.system (e i) (t i)
      ((x i).localFork (hc i) (ha i))) := by
  obtain ⟨y,hp⟩ := h.localSearch hc
  exact y.fixedDispatch (fun i => (x i).locked (hc i)) ha ht hp e

theorem clusterDispatch (h : Visible Γ x) (hc : ∀ i, 2 ≤ (x i).occupied.card)
    (ht : Word Γ t) (e : α → Job) :
    Word Γ (fun i => dispatch Job.system (e i) (t i) ((x i).clusterFork (hc i))) := by
  obtain ⟨y,hp,hb⟩ := h.clusterSearch hc
  let b := fun i => ((x i).clusterCut (hc i)).lift (F i).P
  have hs := fun i => ((x i).clusterCut (hc i)).stable_lift (F i).P (x i).z.domain.stable
  have l := y.low (x := fun i => (x i).clusterPart (hc i)) (b := b) hb hs
  have r := y.high (x := fun i => (x i).clusterPart (hc i)) (b := b) hb hs
  have q := y.groupTag (x := fun i => (x i).clusterPart (hc i)) (b := b) hb
  exact visit_word (l.key false) (save_word 0 (hp.append q) (r.key false) ht)

end GI.RAM.First.Quartic.LabelScheme.Visible
