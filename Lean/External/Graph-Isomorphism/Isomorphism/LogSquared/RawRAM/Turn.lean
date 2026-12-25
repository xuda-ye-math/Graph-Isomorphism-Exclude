module

public import Isomorphism.LogSquared.RawRAM.Cursor

@[expose] public section

/-! # Idle sections and strict sections on the same bounded traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {E : Rule} {x : α → StageInput} {extra : α → Bits}

theorem turn (impl : Effective E) (q : ∀ i, Cursor (x i))
    (y : ∀ i, (x i).sample.t.Pairs) (f : ∀ i, Replies (x i).F (x i).hd)
    (s : ∀ i, Item (x i).F (x i).hd → Script) (src : Base Γ x extra)
    (lower : Word Γ (fun i => (q i).B.generatorBits))
    (upper : Word Γ (fun i => (x i).F.leftover.generatorBits))
    (built : ∀ i, (q i).Built)
    (hy : Word Γ (fun i => (x i).sample.pairs (y i)))
    (hv : ∀ i, (x i).sample.t.Valid (q i).next.B (y i))
    (ok : ∀ i, ∀ a ∈ (leg (q i) (y i)).requests (f i),
      Accepts E (extra i) (x i) a (f i a) (s i a)) :
    Plays Γ (fun i => ((leg (q i) (y i)).requests (f i)).flatMap (s i))
      (fun i => (x i).sample.pairs ((leg (q i) (y i)).run (f i))) := by
  apply Plays.ifTest (Cursor.test q src.engine lower upper)
  · intro β g he
    apply (Plays.done (hy.reindex g)).congr
    · intro i
      rw [skip _ _ (he i)]
      rfl
    · intro i
      rw [skip _ _ (he i)]
      rfl
  · intro β g he
    let r := fun i => (q (g i)).active (he i)
    have eq (i) : send (r i) (y (g i)) = leg (q (g i)) (y (g i)) :=
      active _ _ (he i)
    have found := Cursor.advance q src.engine lower upper built
    have h := single_step impl r (fun i => y (g i)) (fun i => f (g i)) (fun i => s (g i))
      (src.reindex g) (lower.reindex g) (found.reindex g) (hy.reindex g)
      (fun i => hv (g i)) (fun i a ha => ok (g i) a (by erw [← eq i]; exact ha))
    apply h.congr
    · intro i
      erw [eq i]
      rfl
    · intro i
      erw [eq i]
      rfl

end GI.LogSquared.Feedback.RawPlay
end
