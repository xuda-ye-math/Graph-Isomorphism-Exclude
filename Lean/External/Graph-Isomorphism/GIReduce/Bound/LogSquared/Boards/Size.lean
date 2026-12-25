module

public import GIReduce.Bound.LogSquared.Boards.Carry

@[expose] public section

/-!
# The retained letters at each projection fit a single short orbit or a natural alphabet
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]

variable (a : Slot F)

abbrev Fiber := {t : (alpha a).Index // Keep S (atSlot a t)}

theorem populated : Nonempty (Fiber S a) := by
  rcases lt_or_ge (letters (Atom a)) 9 with h|h
  · obtain ⟨x,_,hx⟩ := has_single S a h
    exact ⟨⟨(single a h x).2.2,hx⟩⟩
  exact ⟨⟨⟨0,(alpha a).positive⟩,natural S _ h⟩⟩

variable (h : letters (Atom (anchor S a)) < 9)
    (g : H) (hg : slots S g (anchor S a) = a)

def translate (x : ShortClass.orbit (tag (anchor S a) h)) :=
  marks S g (single (anchor S a) h x.val)

include hg in
theorem contained (i : Fiber S a) :
    atSlot a i.val ∈ Set.range (translate S a h g) := by
  obtain ⟨u,hu⟩ := i.property h
  let r := anchor S a
  have ht : slots S u r = a := congrArg place hu
  have hs : slots S (g⁻¹*u) r = r := by
    rw [map_mul,Equiv.Perm.mul_apply,ht,map_inv]
    exact (slots S g).symm_apply_eq.mpr hg.symm
  obtain ⟨e,he⟩ := fixed S r h (tag r h) (g⁻¹*u) hs
  refine ⟨⟨_,e,rfl⟩,?_⟩
  change marks S g (single r h (e (tag r h))) = _
  rw [← he,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left]
  exact hu

variable {d : ℕ} (hd : ∀ y : Slot F, EmbedsSym d (Atom y))
include hd

theorem short (main : GI.CFSG) (h : letters (Atom (anchor S a)) < 9) :
    Nat.card (Fiber S a) ≤ d^ShortClass.degreePower := by
  obtain ⟨v,hv⟩ := reaches S a
  let f : Fiber S a → Set.range (translate S a h v) :=
    fun i => ⟨_,contained S a h v hv i⟩
  have hi : Function.Injective f := by
    intro i k hk
    exact Subtype.ext (atSlot_injective a (congrArg Subtype.val hk))
  apply (Nat.card_le_card_of_injective _ hi).trans
  refine (Nat.card_le_card_of_surjective (Set.rangeFactorization (translate S a h v))
    Set.rangeFactorization_surjective).trans ?_
  rw [Nat.card_coe_set_eq]
  exact small _ h (hd _) main

def span (d : ℕ) := (d+2)^(ShortClass.degreePower+1)

theorem bound (main : GI.CFSG) : Nat.card (Fiber S a) ≤ span d := by
  rcases lt_or_ge (letters (Atom a)) 9 with hs|hl
  · exact (short S a hd main ((letters_anchor S a).trans_lt hs)).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right d 2) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have ht : Nat.card (Fiber S a) ≤ Nat.card (alpha a).Index :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Alphabet.Index,Nat.card_fin,Alphabet.large_card _ hl] at ht
  exact ht.trans ((letters_bound a (hd a) hl).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

end GI.LogSquared.Boards
end
