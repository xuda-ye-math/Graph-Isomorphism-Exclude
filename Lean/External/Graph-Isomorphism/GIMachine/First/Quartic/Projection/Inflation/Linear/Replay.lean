module

public import GIReduce.Bound.Solvable.Paired

@[expose] public section

/-!
# Replaying the elementary comparison on nonempty sets of positions

The interface records the order of the successful and failed trials.
Each left result determines the input of the right test. The supplied
singleton procedure sees the doubly compressed coset used by the
certified algorithm. No visit counters occur in the interface.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Position GI.Position.Equalizer GI.Faithful.Layer

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}

abbrev Pair (S : Type) := GeneratorCoset (S × S)
abbrev Reply (S : Type) := Option (Pair S)
abbrev Slots (q : ℕ) := Finset (Fin q)

def Trial (R : Slots q → Pair S → Reply S → Prop) (J K : Slots q)
    (a : Pair S) (y : Reply S) : Prop :=
  (R J a none ∧ y = none) ∨ ∃ b, R J a (some b) ∧ R K b y

def half (I : Slots q) := (indices q).first I (I.card/2)

variable {w : S →* Wreath G (Fin q)} {f : G →* H} {rate : ℕ}
  (leaf : AtOne w f rate) (test : List (S × S) → S × S → Bool)

structure Rules (R : Slots q → Pair S → Reply S → Prop) : Prop where
  one : ∀ (i : Fin q) (a : Pair S) (e : Site w f i (compact test (compact test a))) hl,
    R {i} a (BudgetTest.shorten test (leaf i _ e hl).data.answer)
  fork : ∀ (I : Slots q) (a : Pair S) (ys : List (Reply S)), 2 ≤ I.card →
    (spread (Equalizer.positions w) (half I) (compact test a)).length ≤ 2^I.card →
    List.Forall₂ (Trial R (half I) (I \ half I))
      (spread (Equalizer.positions w) (half I) (compact test a)) ys →
    R I a (BudgetTest.shorten test (GeneratorCoset.merge ys))

private theorem paired_map {α β : Type} (P : α → β → Prop) (l : List α)
    (g : {x // x ∈ l} → β) (h : ∀ x, P x.val (g x)) :
    List.Forall₂ P l (l.attach.map g) := by
  have aux (s : List {x // x ∈ l}) : List.Forall₂ P (s.map Subtype.val) (s.map g) := by
    induction s with
    | nil => exact .nil
    | cons x _ ih => exact .cons (h x) ih
  simpa only [List.attach_map_subtype_val] using aux l.attach

variable {leaf test} {R : Slots q → Pair S → Reply S → Prop}
    (rules : Rules leaf test R) (ok : MembershipSpec test) [Finite S]

def ExecutesLevel (n : ℕ) : Prop :=
  ∀ (I : Slots q) (hi : I.card ≤ n), 0 < I.card →
    ∀ (a : Pair S) ha hp, R I a (compute leaf test ok n I hi a ha hp).data.answer

private theorem trial_run {n : ℕ} (ih : ExecutesLevel (leaf := leaf) (R := R) ok n)
    {I J : Slots q} (hj : J ⊆ I) (hl : J.card ≤ n) (hr : (I \ J).card ≤ n)
    (h₁ : 0 < J.card) (h₂ : 0 < (I \ J).card)
    (b : Pair S) (he : b.solutions ⊆ matched w f)
    (hp : ready w J b) (ht : ready w (I \ J) b) :
    Trial R J (I \ J) b
      (((compute leaf test ok n J hl b he hp).follow hj
        (compute leaf test ok n (I \ J) hr) he ht).data.answer) := by
  have u := ih J hl h₁ b he hp
  unfold Checked.follow
  split
  · rename_i h
    exact Or.inl ⟨h ▸ u,rfl⟩
  · rename_i c h
    exact Or.inr ⟨c,h ▸ u,ih _ hr h₂ c _ _⟩

include rules in
theorem run_level (n : ℕ) : ExecutesLevel (leaf := leaf) (R := R) ok n := by
  induction n with
  | zero =>
    intro I hi hp
    omega
  | succ n ih =>
    intro I hi hp a ha hr
    let b := compact test a
    have hs := (compact_exact test ok a).le
    have hb := hs.trans ha
    have hu := ready_mono w hr hs
    change R I a (BudgetTest.shorten test
      (nextLevel leaf test ok (compute leaf test ok n) I hi b hb hu).data.answer)
    unfold nextLevel
    rw [dite_eq_right (by omega : ¬ I.card = 0)]
    by_cases h : I.card = 1
    · rw [dite_eq_left h]
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      exact rules.one i a _ _
    rw [dite_eq_right h]
    let J := half I
    have hj : J ⊆ I := (indices q).first_subset _ _
    have hk : J.card = I.card/2 := (indices q).first_card _ (by omega)
    have hl := Finset.card_sdiff_of_subset hj
    dsimp only [bisect,collect]
    apply rules.fork I a _ (by omega) (branch_count w I J b hu hj)
    rw [← boundedSpread_eq w hu (show half I ⊆ I from hj),List.map_map]
    apply paired_map
    intro z
    have hz : z.val ∈ spread (Equalizer.positions w) J b :=
      boundedSpread_eq w hu hj ▸ z.property
    have hi' := halves_ready w I J b hu hz
    exact trial_run ok ih hj (by omega) (by omega) (by omega) (by omega)
      z.val ((spread_subset _ _ _ hz).trans hb) hi'.1 hi'.2

include rules in
theorem run_all (hq : 0 < q) (a : Pair S) (ha : a.solutions ⊆ matched w f) :
    ∃ z : Reply S, R Finset.univ a z ∧
      (compareAll leaf test ok a ha).data.answer = BudgetTest.shorten test z := by
  have h : (Finset.univ : Slots q).card = q := by simp
  exact ⟨_,run_level rules ok q Finset.univ h.le (h.symm ▸ hq) a ha (root_ready w _),rfl⟩

end GI.RAM.QuarticProjection.Inflation.Linear
