module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Transition

@[expose] public section

/-!
# A one-frame interface with the original root context
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

namespace Machine

variable {X : Type u} (M : Machine X) {α : Type} (Γ : Context α) (r : α → X)

/-- A frame computes one next message from the node input and the
ordered list of already returned child answers. The input registers
of the original call remain available throughout the iteration. -/
def Handles :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
  (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
  ∀ (x : β → X), (∀ i, M.Visit (r (e i)) (x i)) →
  ∀ (seen todo : β → List X), (∀ i, M.children (x i) = seen i ++ todo i) →
  Word Δ (fun i => M.input (x i)) → Word Δ (fun i => M.log (seen i)) →
    Word Δ (fun i => M.command (x i) (todo i))

variable {M Γ r} {β : Type} {Δ : Context β}

theorem Handles.enter (h : M.Handles Γ r) (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i))
    (s : ∀ i, M.Frame (r (e i))) (hs : Word Δ (fun i => (s i).word)) :
    Word Δ (fun i => encode (s i).enter) := by
  have hi : Word Δ (fun i => M.input (s i).node) :=
    (leading hs).congr fun i => by simp only [Frame.word,entry,part_wrap]
  have hl : Word Δ (fun i => M.log (s i).seen) :=
    (leading (suffix hs)).congr fun i => by simp only [Frame.word,entry,rest_wrap,part_wrap]
  have hc := h e k he (fun i => (s i).node) (fun i => (s i).trail.visit)
    (fun i => (s i).seen) (fun i => (s i).todo) (fun i => (s i).cut) hi hl
  exact (update_word hs hc).congr fun i => (s i).update

theorem Handles.advance (h : M.Handles Γ r) (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i))
    (s : ∀ i, Option (M.Frame (r (e i)))) (hs : Word Δ (fun i => encode (s i))) :
    Word Δ (fun i => encode (M.advance (s i))) := by
  have ht : Num Δ (fun i => bit ((s i).isSome = true)) := by
    apply hs.headField.congr
    intro i
    cases s i <;> simp [encode,bit]
  refine cases_word ht ?_ ?_
  · let j := @Subtype.val β (fun i => (s i).isSome = true)
    let f : ∀ b, M.Frame (r (e (j b))) := fun b => (s (j b)).get b.property
    have eq : ∀ b, some (f b) = s (j b) := fun b => Option.some_get b.property
    have hv : Word (Δ.reindex j) (fun b => (f b).word) := by
      apply (payload (hs.reindex j)).congr
      intro b
      simp only [Function.comp_apply,← eq,encode,body_tag]
    apply Word.congr (h.enter (e ∘ j) k (fun a b => he a (j b)) f hv)
    intro b
    change encode (f b).enter = encode (M.advance (s (j b)))
    rw [← eq]
    rfl
  apply Word.congr (hs.reindex Subtype.val)
  intro b
  have hn : s b.val = none := Option.not_isSome_iff_eq_none.mp b.property
  simp only [Function.comp_apply,hn]
  rfl

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

