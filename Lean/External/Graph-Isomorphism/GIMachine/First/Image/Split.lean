module

public import GIMachine.First.Image.Capped
public import GIMachine.First.Image.Descent

@[expose] public section

/-!
# Selecting the next subgroup

The first successful candidate gives a normal closure. When no candidate
works, a separate computation supplies the next node. For an exhaustive
list this is just the old upper node. An atom only needs one inclusion
test against its normal closure.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ}
    {x : (a : α) → ImageTask (d a) (k a)}
    {U V : (a : α) → Node (x a)}
    {l : (a : α) → List (x a).P}

theorem given_congr (hu : Given Γ x U) (e : ∀ a, V a = U a) : Given Γ x V :=
  (funext e).symm ▸ hu

theorem given_cases {P : α → Prop} (hp : Num Γ (fun a => bit (P a)))
    (yes : Given (Γ.reindex (@Subtype.val α P)) (fun z => x z.val) (fun z => V z.val))
    (no : Given (Γ.reindex (@Subtype.val α (fun a => ¬P a)))
      (fun z => x z.val) (fun z => V z.val)) :
    Given Γ x V :=
  cases_word (f := fun a => (Codec.permutation (x a).b).list.put ((V a).gens.map
    (x a).P.subtype)) hp yes no

namespace Data

theorem hit (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l)
    (hs : ∀ a, (Node.bot (x a)).find (U a) (l a) ≠ none)
    (he : ∀ a g, (Node.bot (x a)).find (U a) (l a) = some g → V a = (Node.bot (x a)).grow g) :
    Given Γ x V := by
  choose g hg using fun a => Option.ne_none_iff_exists'.mp (hs a)
  exact given_congr (h.grow (bottom Γ x) (g := g) (h.found hu hl hg)) (fun a => he a _ (hg a))

set_option maxHeartbeats 600000 in
theorem search (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l)
    (he : ∀ a g, (Node.bot (x a)).find (U a) (l a) = some g → V a = (Node.bot (x a)).grow g)
    (miss : Given (Γ.reindex (@Subtype.val α (fun a =>
      (Node.bot (x a)).find (U a) (l a) = none))) (fun z => x z.val) (fun z => V z.val)) :
    Given Γ x V := by
  let P := fun a => (Node.bot (x a)).find (U a) (l a) = none
  let e := @Subtype.val α (fun a => ¬P a)
  refine given_cases (P := P) (h.missed hu hl) miss ?_
  refine (h.reindex e).hit (V := fun z => V (e z)) (U := fun z => U (e z)) (l := fun z => l (e z))
    (hu.reindex e) (hl.reindex e) ?_ ?_
  · intro z
    exact z.property
  · intro z
    exact he (e z)

theorem decide (h : Data Γ x) (hu : Given Γ x U) (hl : Visible Γ x l)
    (lt : ∀ a, (Node.bot (x a)).group < (U a).group)
    (hits : ∀ a, (Node.bot (x a)).Hits (U a) (l a)) :
    Given Γ x (fun a => (select (U a) (lt a)
      ((Node.bot (x a)).decideBy (U a) (lt a) (l a) (hits a))).upper) := by
  apply h.search hu hl
  · intro a g hg
    unfold Node.decideBy
    split
    · grind
    · rename_i t ht
      have := Option.some.inj (ht.symm.trans hg)
      subst t
      rfl
  · let e := @Subtype.val α (fun a => (Node.bot (x a)).find (U a) (l a) = none)
    apply given_congr (U := fun z => U (e z)) (hu.reindex e)
    intro a
    have := a.property
    unfold Node.decideBy
    split
    · rfl
    · grind

theorem exhaustive (h : Data Γ x) (hu : Given Γ x U)
    (lt : ∀ a, (Node.bot (x a)).group < (U a).group)
    (le : ∀ a, (Node.bot (x a)).width (U a) ≤ SplitWork.threshold (x a)) :
    Given Γ x (fun a => (select (U a) (lt a)
      ((Node.bot (x a)).exhaustive (U a) (lt a))).upper) :=
  h.decide hu (h.enumeration hu lt le) lt (fun a =>
    (Node.bot (x a)).hits (U a) ((Node.bot (x a)).enumerate (U a) (lt a).le))

theorem atom (h : Data Γ x) (hu : Given Γ x U)
    (hard : ∀ a, (Node.bot (x a)).Hard (U a))
    (t : (a : α) → (Node.bot (x a)).Atom (U a))
    (ht : Scan.Table Γ (fun a => (t a).elem.val)) :
    Given Γ x (fun a => (select (U a) (hard a).strict
      ((Node.bot (x a)).useAtom (U a) (hard a).strict (hard a).perfect (t a))).upper) := by
  have hg := h.grow (bottom Γ x) (g := fun a => (t a).elem) ht
  have hi := h.included hu hg
  apply Word.congr (Word.iteEq hi (Num.const Γ 1) hu hg)
  intro a
  dsimp only
  unfold Node.useAtom
  split_ifs
  · rfl
  · exact (‹¬_› ((bit_eq _).mp ‹bit _ = 1›)).elim
  · exact (‹¬bit _ = 1› (bit_true ‹_›)).elim
  · rfl

end Data

end GI.RAM.First.Image
