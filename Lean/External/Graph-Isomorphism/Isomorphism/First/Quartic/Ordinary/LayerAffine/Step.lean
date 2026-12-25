module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Section
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Source
public import Isomorphism.Quartic.Affine.Entry.Result

@[expose] public section

/-!
# The next event of one affine step

The incoming pair is already valid at the upper slice. A present
answer therefore passes the agreement check. A negative answer
returns immediately without consuming any part of the tape.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Section

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary
open GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {k b : ℕ} {A : Solver k} {ha : Priced A b}
    (build : Build A ha) (r : α → Section)
    (z : ∀ i, (r i).x.sample.t.Pairs) (f : ∀ i, Answers (r i).x k)
    (pre rem : ∀ i, List (Job (r i).x k)) (tail : α → Bits)
    (src : Source Γ (fun i => (r i).x))
    (lower : Word Γ (fun i => (r i).B.generatorBits))
    (upper : Word Γ (fun i => (r i).U.generatorBits))
    (hz : Word Γ (fun i => (r i).x.sample.pairs (z i)))
    (hv : ∀ i, (r i).x.sample.t.Valid (r i).U (z i))
    (hf : ∀ i, Good (r i).x (f i) (((r i).send A ha (z i)).requests (f i)))
    (split : ∀ i, pre i ++ rem i = ((r i).send A ha (z i)).requests (f i))
    (rest : ∀ i, rem i ≠ [] → tail i = [])
    (ht : Word Γ (fun i => tape (r i).x (f i) (pre i) ++ tail i))

include build src lower upper hz hv hf split rest ht

set_option maxHeartbeats 900000 in
theorem entered (p : ∀ i, GeneratorCoset ((r i).x.sample.t.Source × (r i).x.sample.t.Source))
    (he : ∀ i, (z i).answer = some (p i)) :
    Word Γ (fun i => event
      (Driver.frame ((r i).x.sample.pairs (((r i).send A ha (z i)).run (f i))) ++ tail i)
      (questions (r i).x (rem i))) := by
  have ok := fun i => TopQuestion.agree_exact (t := (r i).x.sample.t) ⟨z i,hv i⟩ (he i)
  let v := fun i => (r i).site (p i) (ok i)
  have hp : Engine.AtPairs Γ (fun i => (r i).x.sample) (fun i => ⟨some (p i),1⟩) := by
    apply Word.congr hz
    intro i
    rw [Engine.Sample.pairs,he]
    rfl
  obtain ⟨request,pair,_⟩ := @Engine.entriesAt .frame α Γ (fun i => (r i).x.sample)
    (fun i => (r i).B) (fun i => (r i).U) (fun i => (r i).vector) p
    src.engine lower upper (fun i => (r i).above) hp ok
  have vis : Visible Γ v := ⟨src.data,src.scale,src.work,src.topDegree,src.top,src.size,
    lower,upper,pair,request⟩
  have trace (i : α) : ((r i).send A ha (z i)).requests (f i) =
      ((v i).plan A ha).requests (f i) := by
    erw [(r i).present A ha (z i) (p i) (ok i) (he i)]
    exact (v i).trace A ha (f i)
  have out := build v f pre rem tail vis (fun i => trace i ▸ hf i)
    (fun i => (split i).trans (trace i)) rest ht
  have back : Word Γ (fun i => event
      (Driver.frame ((r i).x.sample.pairs ((v i).e.restore (((v i).plan A ha).run (f i)))) ++ tail i)
      (questions (r i).x (rem i))) := by
    apply finish out
    intro β g h
    obtain ⟨_,_,restore⟩ := @Engine.entriesAt .frame β (Γ.reindex g) (fun i => (r (g i)).x.sample)
      (fun i => (r (g i)).B) (fun i => (r (g i)).U) (fun i => (r (g i)).vector)
      (fun i => p (g i)) (src.engine.reindex g) (lower.reindex g) (upper.reindex g)
      (fun i => (r (g i)).above) (Word.reindex hp g) (fun i => ok (g i))
    exact restore (fun i => ((v (g i)).plan A ha).run (f (g i))) h
  apply back.congr
  intro i
  erw [(r i).present A ha (z i) (p i) (ok i) (he i)]
  exact congrArg (fun w => event
    (Driver.frame ((r i).x.sample.pairs w) ++ tail i)
    (questions (r i).x (rem i))) ((v i).returned A ha (f i)).symm

theorem replay :
    Word Γ (fun i => event
      (Driver.frame ((r i).x.sample.pairs (((r i).send A ha (z i)).run (f i))) ++ tail i)
      (questions (r i).x (rem i))) := by
  have test : Num Γ (fun i => bit ((z i).answer = none)) := by
    apply (hz.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
    intro i
    rw [Engine.Sample.pairs]
    cases (z i).answer with
    | none => exact (bit_true rfl).symm
    | some a => exact (bit_false (Option.some_ne_none a)).symm
  apply cases_word (P := fun i => (z i).answer = none) test
  · let e := @Subtype.val α (fun i => (z i).answer = none)
    apply ((Word.const _ (false :: Driver.frame [false])).append (ht.reindex e)).congr
    intro i
    have h := split i.val
    rw [(r i.val).absent A ha _ i.property] at h ⊢
    change pre i.val ++ rem i.val = [] at h
    obtain ⟨hp,hr⟩ := List.append_eq_nil_iff.mp h
    change (false :: Driver.frame [false]) ++ (tape _ _ (pre i.val) ++ tail i.val) = _
    rw [hp,hr]
    rfl
  · let e := @Subtype.val α (fun i => (z i).answer ≠ none)
    have h : ∀ i, ∃ a, (z (e i)).answer = some a := by
      intro i
      cases he : (z (e i)).answer with
      | none => exact (i.property he).elim
      | some a => exact ⟨a,rfl⟩
    choose p he using h
    exact entered build (fun i => r (e i)) (fun i => z (e i)) (fun i => f (e i))
      (fun i => pre (e i)) (fun i => rem (e i)) (tail ∘ e)
      (src.reindex e) (lower.reindex e) (upper.reindex e) (hz.reindex e)
      (fun i => hv (e i)) (fun i => hf (e i)) (fun i => split (e i))
      (fun i => rest (e i)) (ht.reindex e) p he

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Section
