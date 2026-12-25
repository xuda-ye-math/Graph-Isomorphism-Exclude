module

public import GIMachine.First.Image.Locate
public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic

@[expose] public section

/-!
# Ordered search with a default

Both digit search and root search retain the first successful candidate.
A missing candidate selects the supplied default without making an
assumption about the predicate or the size of the candidate list.
-/

namespace GI.RAM.Quartic.Norm

open Formula First.Image First.Quartic.Inflation.Solvable.Multiplicative

variable {α : Type} {Γ : Context α}

theorem findEncoded {Z : α → Type} (l : ∀ a, List (Z a)) (q : ∀ a, Z a → Bool)
    (f : ∀ a, Z a → Bits) (d : ∀ a, Z a) (hd : Word Γ (fun a => f a (d a)))
    (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2)))
    (hq : Num (Γ.bindFin (fun a => (l a).length))
      (fun z => bit (q z.1 ((l z.1).get z.2) = true))) :
    Word Γ (fun a => f a (((l a).find? (q a)).getD (d a))) := by
  let P := fun a => (l a).find? (q a) = none
  refine cases_word (P := P) (find_none (l := l) (q := q) hl hq) ?_ ?_
  · apply (hd.reindex _).congr
    intro b
    rw [show (l b.val).find? (q b.val) = none from b.property]
    rfl
  let e := @Subtype.val α fun a => ¬ P a
  choose g hg using fun b : {a // ¬ P a} => Option.ne_none_iff_exists'.mp b.property
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have nxt := extend inc (fun a => (l a).length)
  obtain ⟨i,hi,eq⟩ := find_some (l := fun b => l (e b)) (q := fun b => q (e b))
    (hl.reindex e) (hq.weaken nxt) (g := g) hg
  apply (get_word (w := fun b j => f (e b) ((l (e b)).get j))
    (hf.weaken nxt) i hi).congr
  intro b
  change f (e b) _ = f (e b) (((l (e b)).find? (q (e b))).getD (d (e b)))
  rw [eq b,hg b]
  rfl

theorem searchRange {r : α → ℕ} (q : α → ℕ → Bool) (hr : Num Γ r)
    (hq : Num (Γ.bindFin r) (fun z => bit (q z.1 z.2.val = true))) :
    Num Γ (fun a => ((List.range (r a)).find? (q a)).getD 0) := by
  let l := fun a => List.range (r a)
  let n := fun a => (l a).length
  have hn : Num Γ n := hr.congr fun a => List.length_range.symm
  have hi : Num (Γ.bindFin n) (fun z => (l z.1).get z.2) :=
    (Num.finIndex Γ n).congr fun _ => by simp [l]
  refine findEncoded l q (fun _ => ones) (fun _ => 0) (Word.const Γ []) hn hi.ones ?_
  let e := fun z : Σ a, Fin (n a) => (⟨z.1,⟨z.2.val,by
    simpa only [n,l,List.length_range] using z.2.isLt⟩⟩ : Σ a, Fin (r a))
  have inc : Inclusion (Γ.bindFin r) (Γ.bindFin n) e := by
    refine ⟨id,?_⟩
    rintro (_|_) _ <;> rfl
  exact (hq.weaken inc).congr fun z => by simp [e,l]

end GI.RAM.Quartic.Norm
