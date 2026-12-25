module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Range
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Finite tagged families of stack methods

A method consumes only its payload. Its recursive requests already
carry their tags. The same initial dispatch processes calls and
returns, and never relies on proof fields from a rule.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Formula Image Derivation

private theorem dispatch (n : ℕ) {α : Type} {Γ : Context α}
    (i : α → ℕ) (hi : Num Γ i) (lt : ∀ a, i a < n)
    (w : α → Bits)
    (step : ∀ k, k < n → ∀ {β : Type} (e : β → α), (∀ b, i (e b) = k) →
      Word (Γ.reindex e) (fun b => w (e b))) :
    Word Γ w := by
  induction n generalizing α with
  | zero =>
    exact (Word.const Γ []).congr fun a => False.elim (Nat.not_lt_zero _ (lt a))
  | succ n ih =>
    apply cases_word (LabelScheme.bit_eq_num hi (Num.const Γ n))
    · exact step n (Nat.lt_succ_self _) Subtype.val (fun b => b.property)
    · let e := @Subtype.val α (fun a => i a ≠ n)
      refine ih (fun a => i (e a)) (hi.reindex e)
        (fun a => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (lt _)) a.property)
        (fun a => w (e a)) ?_
      intro k hk β f hf
      exact step k (Nat.lt_succ_of_lt hk) (e ∘ f) hf

def catalogue (n : ℕ) (r : ℕ → Rule → Prop) (x : Rule) :=
  ∃ i, i < n ∧ ∃ y, r i y ∧ prepend i y = x

theorem admitted {n : ℕ} {r : ℕ → Rule → Prop} {i : ℕ} {y : Rule}
    (hi : i < n) (hy : r i y) : catalogue n r (prepend i y) :=
  ⟨i,hi,y,hy,rfl⟩

theorem catalogue_runs {n : ℕ} {r : ℕ → Rule → Prop}
    (h : ∀ i, i < n → Runs (r i)) : Runs (catalogue n r) := by
  constructor
  · intro α Γ x hx hw
    choose i hi y hy eq using hx
    have w : Word Γ (fun a => Codec.nat.put (i a) ++ (y a).input) :=
      hw.congr fun a => congrArg Rule.input (eq a).symm
    have ht : Num Γ i := w.headField.congr fun _ => field_zero _ _
    have hb : Word Γ (fun a => (y a).input) :=
      (w.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _
    refine dispatch n i ht hi _ ?_
    intro k hk β e he
    have hr : ∀ b, r k (y (e b)) := fun b => he b ▸ hy (e b)
    apply ((h k hk).down (y ∘ e) hr (hb.reindex e)).congr
    intro b
    rw [← eq (e b)]
    rfl
  · intro α Γ x l hx hc hw hy
    choose i hi y hr eq using hx
    have w : Word Γ (fun a => Codec.nat.put (i a) ++ (y a).input) :=
      hw.congr fun a => congrArg Rule.input (eq a).symm
    have ht : Num Γ i := w.headField.congr fun _ => field_zero _ _
    have hb : Word Γ (fun a => (y a).input) :=
      (w.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _
    refine dispatch n i ht hi _ ?_
    intro k hk β e he
    exact (h k hk).up (y ∘ e) (l ∘ e) (fun b => he b ▸ hr (e b))
      (fun b => (congrArg Rule.call (eq (e b))).trans (hc (e b)))
      (hb.reindex e) (hy.reindex e)

def leave (w : Bits) : Rule := ⟨w,w,none⟩

def forward (w child out : Bits) : Rule := ⟨w,out,some ⟨child,out,done out⟩⟩

theorem leave_runs : Runs (fun r => r ∈ Set.range leave) := by
  constructor
  · intro α Γ x h hw
    apply ((Word.bit Γ false).append hw).congr
    intro a
    obtain ⟨w,he⟩ := h a
    rw [← he]
    rfl
  · intro α Γ x l h hc _ _
    apply (Word.const Γ []).congr
    intro a
    obtain ⟨w,he⟩ := h a
    have hh := hc a
    rw [← he] at hh
    contradiction

theorem forward_runs {T : Type 1} (input child output : T → Bits)
    (down : ∀ {α : Type} {Γ : Context α} (x : α → T),
      Word Γ (fun a => input (x a)) → Word Γ (fun a => child (x a))) :
    Runs (accepts (fun t => forward (input t) (child t) (output t))) := by
  apply runs_of_range
  · intro α Γ x hw
    exact (Word.bit Γ true).append (down x hw)
  · intro α Γ x l hc _ hy
    apply ((Num.const Γ 0).put.append hy).congr
    intro a
    have he : (⟨child (x a),output (x a),done (output (x a))⟩ : Link) = l a :=
      Option.some.inj (hc a)
    rw [← he]
    rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Control
