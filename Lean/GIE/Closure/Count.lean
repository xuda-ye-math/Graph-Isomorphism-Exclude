module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Multiplicities as cardinalities of finite fibers -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

def amount (P : V → Prop) := Nat.card {x // P x}

theorem through {P : V → Prop} {Q : W → Prop} (e : V ≃ W)
    (h : ∀ x, P x ↔ Q (e x)) : amount P = amount Q :=
  Nat.card_congr (e.subtypeEquiv h)

theorem subset [Finite V] {P Q : V → Prop} (h : ∀ x, P x → Q x) :
    amount P ≤ amount Q :=
  Nat.card_le_card_of_injective (fun x : Subtype P => (⟨x.1,h _ x.2⟩ : Subtype Q))
    (fun _ _ e => Subtype.ext (congrArg (fun t : Subtype Q => t.val) e))

theorem strict [Finite V] {P Q : V → Prop} (h : ∀ x, P x → Q x)
    {w : V} (hw : Q w) (hne : ¬P w) : amount P < amount Q := by
  let f : Subtype P → Subtype Q := fun x => ⟨x.1,h _ x.2⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : Subtype Q => t.val) e)
  have hs : ¬Function.Surjective f := by
    intro hs
    obtain ⟨x,hx⟩ := hs ⟨w,hw⟩
    have eq : x.val = w := congrArg Subtype.val hx
    exact hne (eq ▸ x.property)
  classical
  let := Fintype.ofFinite V
  simp only [amount,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f hi hs

theorem amount_sum [Fintype V] (P : V → Prop) [DecidablePred P] :
    amount P = ∑ x : V, if P x then 1 else 0 := by
  rw [amount,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

def Aligned (f : V → C) (g : W → C) := ∃ e : V ≃ W, ∀ x, f x = g (e x)

theorem counts [Finite V] [Finite W] {f : V → C} {g : W → C} :
    Aligned f g ↔ ∀ c, amount (fun x => f x = c) = amount (fun y => g y = c) := by
  constructor
  · rintro ⟨e,h⟩ c
    exact through e (fun x => by rw [h])
  · intro h
    let E (c : C) := Classical.choice (Finite.card_eq.mp (h c))
    exact ⟨Equiv.ofFiberEquiv E,fun x => (Equiv.ofFiberEquiv_map E x).symm⟩

theorem scan [Finite V] [Finite W] {f : V → C} {g : W → C} :
    Aligned f g ↔ ∀ c, (c ∈ Set.range f ∨ c ∈ Set.range g) →
      amount (fun x => f x = c) = amount (fun y => g y = c) := by
  rw [counts]
  refine ⟨fun h c _ => h c,fun h c => ?_⟩
  by_cases e : c ∈ Set.range f ∨ c ∈ Set.range g
  · exact h c e
  have : IsEmpty {x // f x = c} := ⟨fun x => e (.inl ⟨_,x.2⟩)⟩
  have : IsEmpty {x // g x = c} := ⟨fun x => e (.inr ⟨_,x.2⟩)⟩
  simp [amount]

end GIE.Closure
