module

public import GIMachine.First.Quartic.Projection.Listed.Safe
public import Isomorphism.First.Quartic.Projection.Listed.Spread.Word
public import Isomorphism.First.Quartic.Projection.Cyclic.Single

@[expose] public section

/-!
# The data needed by the equality traversal

An outer permutation is read from the numbered table of a generator.
At a single position it suffices to compare the images of its anchor.
A caller with a different singleton operation can instead supply the
formula for that operation directly.
-/

namespace GI.RAM.QuarticProjection.Listed

open Formula First First.Affine.Chart

variable {α : Type} (Γ : Context α) (M : α → Model)

structure Data : Prop where
  hn : Num Γ (fun a => (M a).n)
  hq : Num Γ (fun a => (M a).q)
  hc : ∃ B, Num Γ B ∧ ∀ a, 2 ^ (M a).q ≤ B a
  outer : Spread.Visible Γ M

structure Visible : Prop where
  hn : Num Γ (fun a => (M a).n)
  hq : Num Γ (fun a => (M a).q)
  hy : Num Γ (fun a => Fintype.card (M a).Y)
  hc : ∃ B, Num Γ B ∧ ∀ a, 2 ^ (M a).q ≤ B a
  outer : Spread.Visible Γ M
  anchors : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ i : ∀ b, Fin (M (e b)).q, Num Δ (fun b => (i b).val) →
    Seed.Matches Δ (fun b => (M (e b)).R.action)
      (fun b => (M (e b)).R.anchor (i b)) (fun b => (M (e b)).u)

structure Custom (L : ∀ a, (M a).Leaf) : Prop where
  hn : Num Γ (fun a => (M a).n)
  hq : Num Γ (fun a => (M a).q)
  hc : ∃ B, Num Γ B ∧ ∀ a, 2 ^ (M a).q ≤ B a
  outer : Spread.Visible Γ M
  leaf : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (i : ∀ b, Fin (M (e b)).q) (p : ∀ b, (M (e b)).Pair),
    Num Δ (fun b => (i b).val) → Word Δ (fun b => (M (e b)).coset (p b)) →
    Word Δ (fun b => (M (e b)).answer (L (e b) (i b) (p b)))

variable {Γ M} {L : ∀ a, (M a).Leaf}

theorem Visible.custom (V : Visible Γ M) : Custom Γ M (fun a => (M a).single) := by
  refine ⟨V.hn,V.hq,V.hc,V.outer,?_⟩
  intro β Δ e inc i p hi hp
  exact Cyclic.single_model (fun b => M (e b)) i p (V.hn.weaken inc)
    (V.hy.weaken inc) (V.anchors inc i hi) hp

theorem Custom.data (V : Custom Γ M L) : Data Γ M := ⟨V.hn,V.hq,V.hc,V.outer⟩

theorem Data.weaken (V : Data Γ M) {β : Type} {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Data Δ (fun b => M (e b)) := by
  obtain ⟨B,hB,hc⟩ := V.hc
  exact ⟨V.hn.weaken inc,V.hq.weaken inc,⟨_,hB.weaken inc,fun b => hc (e b)⟩,
    Spread.Visible.weaken (M := M) V.outer inc⟩

theorem Custom.weaken (V : Custom Γ M L) {β : Type} {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Custom Δ (fun b => M (e b)) (fun b => L (e b)) := by
  have D := V.data.weaken inc
  refine ⟨D.hn,D.hq,D.hc,D.outer,?_⟩
  intro γ Θ f nxt
  exact V.leaf (e := e ∘ f) ⟨nxt.port ∘ inc.port, fun i c =>
    (nxt.value (inc.port i) c).trans (inc.value i (f c))⟩

end GI.RAM.QuarticProjection.Listed
