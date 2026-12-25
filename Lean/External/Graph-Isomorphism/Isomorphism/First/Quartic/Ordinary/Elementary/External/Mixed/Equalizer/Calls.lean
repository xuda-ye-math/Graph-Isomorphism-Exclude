module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Exposed

@[expose] public section

/-!
# The three intersection arms of the mixed dispatcher

The retained arm uses the compressed child presentation. Its
point numbering is unchanged and its position order is the
filtered list of the parent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.Position.Batches.Mixed (Presentation Node)

universe w r s

variable {α : Type} {Γ : Formula.Context α} {G P : α → Type} {ι : α → Type r} {F : α → Type s}
    [∀ i, Group (G i)] [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (ι i)] [∀ i, Field (F i)]
    {k b : α → ℕ} (N : ∀ i, Node.{w} (G i) (ι i) (P i) (F i) (k i))
    (v : ∀ i, P i ≃ Fin (b i))

theorem intersection (h : Exposed Γ (fun i => (N i).R) v)
    (q : ∀ i, Coupling.Pair (N i).L)
    (hl : Word Γ (fun i => Pullback.coset (actual (N i).R (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (actual (N i).R (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (actual (N i).R (v i))
      ((N i).intersection (q i)).answer) := by
  let : ∀ i, DecidableEq (N i).L := fun i => (N i).R.actualEq
  exact h.restricted q hl hr

theorem ambientIntersection (h : Exposed Γ (fun i => (N i).R) v)
    (q : ∀ i, Coupling.Pair (N i).A.ambient)
    (hl : Word Γ (fun i => Pullback.coset (ambient (N i).R (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (ambient (N i).R (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (ambient (N i).R (v i))
      ((N i).ambientIntersection (q i)).answer) := by
  let : ∀ i, DecidableEq (N i).A.ambient := fun i => (N i).A.ambientEq
  exact h.full q hl hr

variable (C : ∀ i, (N i).Cover) (j : ∀ i, (C i).p.Index)

theorem projectedIntersection
    (h : Exposed Γ (fun i => (N i).R.child (C i).p (j i)) v)
    (q : ∀ i, Coupling.Pair ((N i).A.retainedGroup (N i).η (C i).p (j i)))
    (hl : Word Γ (fun i => Pullback.coset (actual ((N i).R.child (C i).p (j i)) (v i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (actual ((N i).R.child (C i).p (j i)) (v i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (actual ((N i).R.child (C i).p (j i)) (v i))
      ((N i).projectedIntersection (C i) (j i) (q i)).answer) := by
  let : ∀ i, DecidableEq ((N i).A.retainedGroup (N i).η (C i).p (j i)) :=
    fun i => ((N i).R.child (C i).p (j i)).actualEq
  exact h.restricted q hl hr

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

