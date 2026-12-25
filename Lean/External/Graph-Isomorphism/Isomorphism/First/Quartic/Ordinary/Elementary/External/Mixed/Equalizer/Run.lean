module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Anchors

@[expose] public section

/-!
# Uniform implementation of an ordered position intersection

The position order and the point numbering are independent. No
bound parameter is read by the recursion except the visible
majorant for the number of subsets of the position domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Formula.Context α} {G S X P : α → Type} {n : α → ℕ}
    [∀ i, Group (G i)] [∀ i, Group (S i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (S i)]
    {w : ∀ i, S i →* Wreath (G i) (X i)} (d : ∀ i, Tables.Subset.Domain (X i))
    (R : ∀ i, Domain (w i) (P i))
    {b : α → ℕ} (v : ∀ i, P i ≃ Fin (b i))
    (hq : Num Γ (fun i => Fintype.card (X i))) (hb : Num Γ b)
    (hc : ∃ B, Num Γ B ∧ ∀ i, 2 ^ Fintype.card (X i) ≤ B i)
    (marks : Word Γ (fun i => Codec.nat.list.put (ranks (d i) (R i) (v i))))

include hq hb hc marks

theorem visible : Listed.Visible Γ (fun i => paired (d i) (R i) (v i)) := by
  have hy : Num Γ (fun i => Fintype.card (P i)) := by
    apply hb.congr
    intro i
    exact ((Fintype.card_congr (v i)).trans (Fintype.card_fin _)).symm
  refine ⟨hq.add hb,hq,hy,hc,Spread.visible _ (fun i => front (d i) (R i) (v i)) hq,?_⟩
  intro β Δ e inc j hj
  exact at_anchor (fun a => d (e a)) (fun a => R (e a)) (fun a => v (e a))
    (hq.weaken inc) (hb.weaken inc) j hj (marks.weaken inc)

theorem run (hw : ∀ i, Function.Injective (w i)) (q : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset (cover (d i) (R i) (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (cover (d i) (R i) (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (cover (d i) (R i) (v i))
      (Equalizer.solve (R i) (d i) (q i) (hw i)).answer) :=
  solve d R (fun i => cover (d i) (R i) (v i)) (fun i => faithful (d i) (R i) (v i))
    q hl hr hw (visible d R v hq hb hc marks)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

