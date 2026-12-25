module

public import GIMachine.First.Quartic.Projection.Listed.Merge.Result
public import Isomorphism.First.Quartic.Projection.Listed.Parts

@[expose] public section

/-!
# Returning from one half of a test

Only a successful first half starts a new comparison. All other
returns append an answer to the saved batch. A completed root has
no saved batch and remains stationary.
-/

namespace GI.RAM.QuarticProjection.Listed.Parts

open Formula First.Image

variable {α : Type} {Γ : Context α}
    (M : α → Model) (L : ∀ a, (M a).Leaf)
    (s : ∀ a, (M a).Stack) (z : ∀ a, Option (M a).Pair)

theorem flag {w : α → Bits} (h : Word Γ w) :
    Num Γ (fun a => bit ((w a).headD false = true)) := by
  apply (h.iteTop (Word.bit Γ true) (Word.const Γ [])).length.congr
  intro a
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem back (k : α → Bool) (b : ∀ a, (M a).Batch)
    (hs : Word Γ (fun a => (M a).stack ((k a,b a)::s a)))
    (hz : Word Γ (fun a => (M a).answer (z a))) :
    Word Γ (fun a => (M a).forward (L a) (.value (z a),(k a,b a)::s a)) := by
  have rest : Word Γ (fun a => Driver.frame ((M a).batch (b a)) ++ (M a).stack (s a)) :=
    hs.drop (Num.const Γ 1)
  obtain ⟨hb,ht⟩ := Spread.unframe _ _ rest
  obtain ⟨hd,hl,hr,hg,ha⟩ := Spread.batch_read M b hb
  have yes : Num Γ (fun a => bit (k a = true ∧ (z a).isSome = true)) := by
    refine (bit_and (flag hs) (flag hz)).congr ?_
    intro a
    cases z a <;> rfl
  refine branch yes ?_ ?_
  · intro β e he
    have some (x : β) : ∃ p, z (e x) = .some p := Option.isSome_iff_exists.mp (he x).2
    choose p heq using some
    have hp : Word (Γ.reindex e) (fun x => (M (e x)).coset (p x)) := by
      apply ((hz.reindex e).drop (Num.const _ 1)).congr
      intro x
      dsimp only [Function.comp_apply]
      rw [heq]
      rfl
    have pending := (push M s false b hb ht).reindex e
    have test := test (fun x => M (e x)) _ (fun x => (b (e x)).right) p
      (hd.reindex e) (hr.reindex e) hp
    refine (tag false (frame test pending)).congr ?_
    intro x
    rw [(he x).1,heq]
    rfl
  intro β e he
  let b' := fun a => (b a).add (z a)
  have ha' : Word Γ (fun a => (M a).results (b' a).answers) := by
    apply (ha.append (First.Listed.Pack.frame_word hz)).congr
    exact fun a => ((M a).results_append _ _).symm
  have saved := scan M b' (Spread.batch_write M b' hd hl hr hg ha')
  refine ((tag false (frame saved ht)).reindex e).congr ?_
  intro x
  specialize he x
  dsimp only [Function.comp_apply,b']
  cases hm : k (e x) <;> cases hu : z (e x) <;> first | rfl | exact (he ⟨hm,by rw [hu]; rfl⟩).elim

theorem ret (hs : Word Γ (fun a => (M a).stack (s a)))
    (ht : Word Γ (fun a => (M a).task (.value (z a)))) :
    Word Γ (fun a => (M a).forward (L a) (.value (z a),s a)) := by
  have hz : Word Γ (fun a => (M a).answer (z a)) := ht.drop (Num.const Γ 1)
  refine empty hs ?_ ?_
  · intro β e he
    refine ((tag false (frame ht hs)).reindex e).congr ?_
    intro x
    specialize he x
    dsimp only [Function.comp_apply]
    cases hu : s (e x) with
    | nil => rfl
    | cons f fs =>
      rw [hu] at he
      contradiction
  intro β e he
  have nonempty (x : β) : ∃ k b l, s (e x) = (k,b)::l := by
    cases h : s (e x) with
    | cons f l => exact ⟨f.1,f.2,l,rfl⟩
    | nil =>
      exfalso
      apply he x
      rw [h]
      rfl
  choose k b l hl using nonempty
  have hstack : Word (Γ.reindex e) (fun x => (M (e x)).stack ((k x,b x)::l x)) :=
    (hs.reindex e).congr fun x => congrArg (M (e x)).stack (hl x)
  apply (back (fun x => M (e x)) (fun x => L (e x)) l (fun x => z (e x)) k b
    hstack (hz.reindex e)).congr
  intro x
  rw [hl]

end GI.RAM.QuarticProjection.Listed.Parts
