module

public import GIMachine.First.Affine.Refine.Response
public import GIMachine.First.Affine.Refine.Seek

@[expose] public section

/-!
# Computing one descent step from an ordered candidate list

On a hit, compute the normal closure and use its order to select the
next interval. On a miss, retain both current endpoints. Cost parameters
and the search for large perfect intervals are absent from the inputs.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables GI.Tables.Fixed Image

variable {α : Type} {Γ : Context α} {d k : α → ℕ} {x : ∀ a, ImageTask (d a) (k a)}
    (S : ∀ a, Span (x a)) {i : α → ℕ}

theorem on_hit (h : Image.Data Γ x) (hw : Word Γ (fun a => (S a).wire))
    (hi : Num Γ i) (hc : Visible Γ x (fun a => (S a).candidates))
    (hit : ∀ a, (S a).bot.find (S a).top (S a).candidates ≠ none) :
    Word Γ (fun a => (S a).reply (i a) ((S a).bot.find (S a).top (S a).candidates)) := by
  obtain ⟨hb,hu⟩ := endpoints (S := S) h hw
  choose g hg using fun a => Option.ne_none_iff_exists'.mp (hit a)
  have hm := found h hb hu hc hg
  have ord := order_num h hm (fun a => (S a).grow_small (hg a))
  apply (Word.iteLt hi ord (Word.append hb hm) (Word.append hm hu)).congr
  intro a
  rw [hg]
  rfl

theorem step_word (I : ∀ a, Search (d a) (k a)) (r : α → Rates)
    (h : Image.Data Γ x) (hw : Word Γ (fun a => (S a).wire))
    (hi : Num Γ i) (hc : Visible Γ x (fun a => (S a).candidates)) :
    Word Γ (fun a => ((S a).step ((I a).splitter (r a)) (i a)).wire) := by
  obtain ⟨hb,hu⟩ := endpoints (S := S) h hw
  let p := fun a => (S a).bot.find (S a).top (S a).candidates = none
  suffices hv : Word Γ (fun a => (S a).reply (i a)
      ((S a).bot.find (S a).top (S a).candidates)) from
    hv.congr (fun a => ((S a).answer (I a) (r a) (i a)).symm)
  refine cases_word (missed h hb hu hc) ?_ ?_
  · apply (hw.reindex (@Subtype.val α p)).congr
    intro z
    have e : (S z.val).bot.find (S z.val).top (S z.val).candidates = none := z.property
    rw [e]
    rfl
  · let e := @Subtype.val α (fun a => ¬p a)
    exact on_hit (fun z => S (e z)) (h.reindex e) (hw.reindex e)
      (hi.reindex e) (hc.reindex e) (fun z => z.property)

end GI.RAM.First.Affine.Refine
