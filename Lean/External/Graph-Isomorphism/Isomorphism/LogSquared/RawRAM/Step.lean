module

public import Isomorphism.LogSquared.RawRAM.Entry
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-! # A negative pair skips the affine queue -/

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

variable {E : Rule} {extra : α → Bits} (impl : Effective E) (r : α → Section)
    (z : ∀ i, (r i).x.sample.t.Pairs) (f : ∀ i, Replies (r i).x.F (r i).x.hd)
    (s : ∀ i, Item (r i).x.F (r i).x.hd → Script)
    (src : Base Γ (fun i => (r i).x) extra)
    (lower : Word Γ (fun i => (r i).B.generatorBits))
    (upper : Word Γ (fun i => (r i).U.generatorBits))
    (hz : Word Γ (fun i => (r i).x.sample.pairs (z i)))
    (hv : ∀ i, (r i).x.sample.t.Valid (r i).U (z i))
    (ok : ∀ i, ∀ q ∈ (send (r i) (z i)).requests (f i),
      Accepts E (extra i) (r i).x q (f i q) (s i q))

include impl src lower upper hz hv ok

theorem single_step :
    Plays Γ (fun i => ((send (r i) (z i)).requests (f i)).flatMap (s i))
      (fun i => (r i).x.sample.pairs ((send (r i) (z i)).run (f i))) := by
  have test : Num Γ (fun i => bit ((z i).answer = none)) := by
    apply (hz.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
    intro i
    rw [Engine.Sample.pairs]
    cases (z i).answer with
    | none => exact (bit_true rfl).symm
    | some a => exact (bit_false (Option.some_ne_none a)).symm
  apply Plays.option test
  · intro β g he
    apply (Plays.done (Word.const (Γ.reindex g) [false])).congr
    · intro i
      rw [absent _ _ (he i)]
      rfl
    · intro i
      rw [absent _ _ (he i)]
      rfl
  · intro β g p he
    exact entered impl (fun i => r (g i)) (fun i => z (g i))
      (fun i => f (g i)) (fun i => s (g i)) (src.reindex g)
      (lower.reindex g) (upper.reindex g) (hz.reindex g)
      (fun i => hv (g i)) (fun i => ok (g i)) p he

end GI.LogSquared.Feedback.RawPlay
end
