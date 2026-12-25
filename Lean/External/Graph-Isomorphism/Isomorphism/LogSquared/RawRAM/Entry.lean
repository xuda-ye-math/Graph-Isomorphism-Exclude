module

public import Isomorphism.LogSquared.RawRAM.Accepted

@[expose] public section

/-! # Returning the affine answer in the original coordinates -/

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

set_option maxHeartbeats 850000 in
theorem entered (p : ∀ i, GeneratorCoset ((r i).x.sample.t.Source × (r i).x.sample.t.Source))
    (he : ∀ i, (z i).answer = some (p i)) :
    Plays Γ (fun i => ((send (r i) (z i)).requests (f i)).flatMap (s i))
      (fun i => (r i).x.sample.pairs ((send (r i) (z i)).run (f i))) := by
  have agree := fun i => TopQuestion.agree_exact (t := (r i).x.sample.t) ⟨z i,hv i⟩ (he i)
  let v := fun i => (r i).site (p i) (agree i)
  have hp : Engine.AtPairs Γ (fun i => (r i).x.sample) (fun i => ⟨some (p i),1⟩) := by
    apply Word.congr hz
    intro i
    rw [Engine.Sample.pairs,he]
    rfl
  obtain ⟨request,pair,_⟩ := @Engine.entriesAt .logSquared α Γ (fun i => (r i).x.sample)
    (fun i => (r i).B) (fun i => (r i).U) (fun i => (r i).vector) p
    src.engine lower upper (fun i => (r i).above) hp agree
  have vis : Data Γ v extra :=
    ⟨src.data,src.top,src.size,lower,upper,pair,request,src.saved⟩
  have replay := play (v := v) f s impl vis
    (fun i => ready (r i) (z i) (p i) (agree i) (f i) (s i) (he i) (ok i))
  have back : Plays Γ (fun i => log (v i) (f i) (s i))
      (fun i => (r i).x.sample.pairs ((v i).e.restore (value (v i) (f i)))) := by
    apply replay.finish
    intro β g h
    obtain ⟨_,_,restore⟩ := @Engine.entriesAt .logSquared β (Γ.reindex g)
      (fun i => (r (g i)).x.sample) (fun i => (r (g i)).B) (fun i => (r (g i)).U)
      (fun i => (r (g i)).vector) (fun i => p (g i)) (src.engine.reindex g)
      (lower.reindex g) (upper.reindex g) (fun i => (r (g i)).above) (Word.reindex hp g)
      (fun i => agree (g i))
    exact restore (fun i => value (v (g i)) (f (g i))) h
  exact back.congr
    (fun i => script_eq (r i) (z i) (p i) (agree i) (f i) (s i) (he i))
    (fun i => congrArg (r i).x.sample.pairs
      (restored (r i) (z i) (p i) (agree i) (f i) (he i)).symm)

end GI.LogSquared.Feedback.RawPlay
end
