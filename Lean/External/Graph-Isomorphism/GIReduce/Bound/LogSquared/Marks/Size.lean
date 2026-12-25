module

public import GIReduce.Bound.LogSquared.Marks.Kernel

@[expose] public section

/-!
# A uniform bound for each retained alphabet

Choose one map from the anchor to the desired position. Every
other map differs by an element stabilizing the anchor, hence
induces a tag in the same automorphism orbit.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

variable (a : F.Active b)

abbrev Fiber := {i : (F.alphabet a.val).Index // Keep F b ⟨a,i⟩}

theorem populated : Nonempty (Fiber F b a) := by
  rcases lt_or_ge (letters (F.Atom a.val)) 9 with h|h
  · obtain ⟨x,_,hx⟩ := has_single F b a h
    exact ⟨⟨(single F b a h x).2,hx⟩⟩
  exact ⟨⟨⟨0,(F.alphabet a.val).positive⟩,natural F b _ h⟩⟩

variable (h : letters (F.Atom (anchor F b a).val) < 9)
    (g : j.cover.group) (hg : F.activeSlots b g (anchor F b a) = a)

def translate (x : ShortClass.orbit (tag F (anchor F b a).val h)) :=
  F.marked b g (single F b (anchor F b a) h x.val)

include hg in
theorem contained (i : Fiber F b a) :
    (⟨a,i.val⟩ : F.Mark b) ∈ Set.range (translate F b a h g) := by
  obtain ⟨u,hu⟩ := i.property h
  let r := anchor F b a
  have ht : F.activeSlots b u r = a := congrArg Sigma.fst hu
  have hs : F.activeSlots b (g⁻¹*u) r = r := by
    rw [map_mul,Equiv.Perm.mul_apply,ht,map_inv]
    exact (F.activeSlots b g).symm_apply_eq.mpr hg.symm
  obtain ⟨e,he⟩ := fixed F b r h (tag F r.val h) (g⁻¹*u) hs
  refine ⟨⟨_,e,rfl⟩,?_⟩
  change F.marked b g (single F b r h (e (tag F r.val h))) = _
  rw [← he,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left]
  exact hu

theorem short (main : GI.CFSG) (h : letters (F.Atom (anchor F b a).val) < 9) :
    Nat.card (Fiber F b a) ≤ d^ShortClass.degreePower := by
  obtain ⟨v,hv⟩ := reaches F b a
  let f : Fiber F b a → Set.range (translate F b a h v) :=
    fun i => ⟨_,contained F b a h v hv i⟩
  have hi : Function.Injective f := by
    intro i k hk
    have hh : (⟨a,i.val⟩ : F.Mark b) = ⟨a,k.val⟩ := congrArg Subtype.val hk
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj hh).2)
  apply (Nat.card_le_card_of_injective _ hi).trans
  refine (Nat.card_le_card_of_surjective (Set.rangeFactorization (translate F b a h v))
    Set.rangeFactorization_surjective).trans ?_
  rw [Nat.card_coe_set_eq]
  exact small F _ h main

def span (d : ℕ) := (d+2)^(ShortClass.degreePower+1)

theorem bound (main : GI.CFSG) : Nat.card (Fiber F b a) ≤ span d := by
  rcases lt_or_ge (letters (F.Atom a.val)) 9 with hs|hl
  · exact (short F b a main ((letters_anchor F b a).trans_lt hs)).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right d 2) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have ht : Nat.card (Fiber F b a) ≤ Nat.card (F.alphabet a.val).Index :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Alphabet.Index,Nat.card_fin,Alphabet.large_card _ hl] at ht
  exact ht.trans ((letters_bound F _ hl).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

end GI.LogSquared.Marks
end
