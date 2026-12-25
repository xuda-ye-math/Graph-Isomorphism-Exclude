module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Presentation

@[expose] public section

/-!
# Data common to all intersections at a mixed presentation

The list of anchor ranks is independent of the subgroup that
presents the question. The visible bound can be inherited from an
earlier level, since retained positions only decrease in number.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

variable {α β : Type} {Γ : Formula.Context α} {G X L P : α → Type} {ι : α → Type v}
    [∀ i, Group (G i)] [∀ i, Group (L i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, DecidableEq (ι i)] {k b : α → ℕ}
    {A : ∀ i, GI.Position.Batches.Mixed.Layout (G i) (X i) (ι i)}
    {η : ∀ i, L i →* (A i).ambient}
    {R : ∀ i, Presentation (A i) (η i) (P i) (k i)}
    {v : ∀ i, P i ≃ Fin (b i)}

structure Exposed (Γ : Formula.Context α)
    (R : ∀ i, Presentation (A i) (η i) (P i) (k i)) (v : ∀ i, P i ≃ Fin (b i)) : Prop where
  count : Num Γ (fun i => Fintype.card (X i))
  width : Num Γ b
  budget : ∃ B, Num Γ B ∧ ∀ i, 2 ^ Fintype.card (X i) ≤ B i
  marks : Word Γ (fun i => anchors (R i) (v i))

namespace Exposed

variable (h : Exposed Γ R v)
include h

theorem degree : Num Γ (fun i => Fintype.card (X i) + b i) :=
  h.count.add h.width

theorem pull {Δ : Formula.Context β} (f : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (f z)) :
    Exposed Δ (fun z => R (f z)) (fun z => v (f z)) := by
  obtain ⟨B,hB,hb⟩ := h.budget
  exact ⟨h.count.pull f r he,h.width.pull f r he,
    ⟨fun z => B (f z),hB.pull f r he,fun z => hb (f z)⟩,h.marks.pull f r he⟩

theorem reindex (f : β → α) :
    Exposed (Γ.reindex f) (fun z => R (f z)) (fun z => v (f z)) :=
  h.pull f id (fun _ _ => rfl)

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

theorem full [∀ i, DecidableEq (A i).ambient] (q : ∀ i, Coupling.Pair (A i).ambient)
    (hl : Word Γ (fun i => Pullback.coset (ambient (R i) (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (ambient (R i) (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (ambient (R i) (v i))
      (Equalizer.solve (R i).domain (R i).positionsDomain (q i)
        (A i).ambient.subtype_injective).answer) :=
  run (fun i => (R i).positionsDomain) (fun i => (R i).domain) v
    h.count h.width h.budget h.marks (fun i => (A i).ambient.subtype_injective) q hl hr

theorem restricted [∀ i, DecidableEq (L i)] (q : ∀ i, Coupling.Pair (L i))
    (hl : Word Γ (fun i => Pullback.coset (actual (R i) (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (actual (R i) (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (actual (R i) (v i))
      (Equalizer.solve ((R i).domain.restrict (η i) (R i).injective) (R i).positionsDomain (q i)
        ((A i).ambient.subtype_injective.comp (R i).injective)).answer) := by
  have hw := run (fun i => (R i).positionsDomain)
    (fun i => (R i).domain.restrict (η i) (R i).injective) v h.count h.width h.budget h.marks
    (fun i => (A i).ambient.subtype_injective.comp (R i).injective) q
    (hl.congr (fun i => by rw [actual_eq])) (hr.congr (fun i => by rw [actual_eq]))
  exact hw.congr (fun i => by rw [actual_eq])

end Exposed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

