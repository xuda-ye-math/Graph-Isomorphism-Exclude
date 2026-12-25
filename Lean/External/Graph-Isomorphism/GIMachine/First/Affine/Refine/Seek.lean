module

public import GIMachine.First.Image.Visible

@[expose] public section

/-!
# Searching a generator list above an arbitrary lower endpoint

For every potential generator the three tests use the same lower
subgroup. In particular the normal closure starts with all lower
generators and the proposed new one.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables.Fixed Image

variable {α : Type} {Γ : Context α} {d k : α → ℕ} {x : ∀ a, ImageTask (d a) (k a)}
    {B U : ∀ a, Node (x a)} {g : ∀ a, (x a).P} {l : ∀ a, List (x a).P}

theorem test (h : Image.Data Γ x) (hb : Given Γ x B) (hu : Given Γ x U)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Num Γ (fun a => bit ((B a).test (U a) (g a) = true)) := by
  have first := h.member hu (g := g) hg
  have second := bit_not (h.member hb (g := g) hg)
  have last := bit_not (h.included hu (h.grow hb (g := g) hg))
  apply (bit_and first (bit_and second last)).congr
  intro a
  rw [Node.test_iff]
  rfl

theorem test_at (h : Image.Data Γ x) (hb : Given Γ x B) (hu : Given Γ x U)
    (hl : Visible Γ x l) (i : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit ((B a).test (U a) ((l a).get (i a)) = true)) :=
  test h hb hu (g := fun a => (l a).get (i a)) (h.entry hl (i := i) hi)

theorem tests (h : Image.Data Γ x) (hb : Given Γ x B) (hu : Given Γ x U)
    (hl : Visible Γ x l) :
    Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit ((B z.1).test (U z.1) ((l z.1).get z.2) = true)) := by
  let m := fun a => (l a).length
  exact test_at (d := fun z : Σ a, Fin (m a) => d z.1) (k := fun z => k z.1)
    (x := fun z => x z.1) (B := fun z => B z.1) (U := fun z => U z.1)
    (l := fun z => l z.1) (Γ := Γ.bindFin m) (h.liftFin m)
    (PermList.liftFin hb m) (PermList.liftFin hu m) (PermList.liftFin hl m)
    (fun z => z.2) (Num.finIndex Γ m)

theorem missed (h : Image.Data Γ x) (hb : Given Γ x B) (hu : Given Γ x U)
    (hl : Visible Γ x l) :
    Num Γ (fun a => bit ((B a).find (U a) (l a) = none)) :=
  find_none (q := fun a => (B a).test (U a))
    (Image.Data.count hl) (tests h hb hu hl)

theorem found (h : Image.Data Γ x) (hb : Given Γ x B) (hu : Given Γ x U)
    (hl : Visible Γ x l) (hs : ∀ a, (B a).find (U a) (l a) = some (g a)) :
    Given Γ x (fun a => (B a).grow (g a)) := by
  obtain ⟨i,hi,e⟩ := find_some (q := fun a => (B a).test (U a))
    (Image.Data.count hl) (tests h hb hu hl) hs
  exact h.grow hb (g := g) (Word.congr (h.entry hl (i := i) hi) (fun _ => by simp only [e]))

end GI.RAM.First.Affine.Refine
