module

public import GIMachine.First.Quartic.Projection.Listed.Spread.Masks
public import Isomorphism.First.Quartic.Projection.Listed.Spread.Word
public import Isomorphism.First.Quartic.Projection.Listed.Spread.Batch

@[expose] public section

/-!
# The first scan after a split

The caller supplies the compacted coset. Derive both masks, split the
coset by the first mask, and emit a batch with no previous results.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula

variable {α : Type} {Γ : Context α}

theorem split (M : α → Model) (I : ∀ a, (M a).SetOfSlots) (p : ∀ a, (M a).Pair)
    (n : α → ℕ) (hout : Visible Γ M) (hn : Num Γ (fun a => (M a).n))
    (hq : Num Γ (fun a => (M a).q)) (hc : Num Γ (fun a => 2 ^ (M a).q))
    (hi : Word Γ (fun a => mask (I a))) (hp : Word Γ (fun a => (M a).coset (p a)))
    (hd : Num Γ n) :
    Word Γ (fun a =>
      let J := (M a).half (I a)
      (M a).batch ⟨n a,J,I a \ J,(M a).spread J (p a),[]⟩) := by
  let J := fun a => (M a).half (I a)
  obtain ⟨lo,hi'⟩ := halves M I hi
  exact batch_write M (fun a => ⟨n a,J a,I a \ J a,(M a).spread (J a) (p a),[]⟩)
    hd lo hi' (word M J p hout hn hq hc lo hp) (Word.const Γ [])

end GI.RAM.QuarticProjection.Listed.Spread
