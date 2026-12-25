module

public import GITheory.Group.Simple.Alternating.Stabilizer
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Membership atoms of four ordered subsets

The zero membership vector labels the complement. We keep all fifteen
other colors, allowing empty fibers, so the group coordinates have a
fixed index set even for an empty union.
-/

namespace GI.Vector.Source.Atoms

abbrev Color := {c : Fin 4 → Bool // c ≠ fun _ => false}

theorem card_color : Fintype.card Color = 15 := by
  have h := Fintype.card_subtype_compl (fun c : Fin 4 → Bool => c = fun _ => false)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_subtype_eq] at h
  exact h

variable {Ω : Type} [DecidableEq Ω] (B : Fin 4 → Finset Ω)

def letters : Finset Ω := Finset.univ.biUnion B

def pattern (x : Ω) (i : Fin 4) : Bool := decide (x ∈ B i)

abbrev Atom (c : Color) := {x : Ω // pattern B x = c.val}

theorem mem_letters (x : Ω) :
    x ∈ letters B ↔ pattern B x ≠ fun _ => false := by
  rw [letters,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩ h
    have he := congrFun h i
    simp [pattern,hi] at he
  · intro h
    by_contra! he
    apply h
    funext i
    simp [pattern,he i (Finset.mem_univ i)]

def unionEquiv : (Σ c : Color, Atom B c) ≃ ↥(letters B) where
  toFun a := ⟨a.2.val,(mem_letters B _).mpr (a.2.property.symm ▸ a.1.property)⟩
  invFun x := ⟨⟨pattern B x.val,(mem_letters B _).mp x.property⟩,x.val,rfl⟩
  left_inv := by
    rintro ⟨⟨c,hc⟩,⟨x,hx⟩⟩
    change pattern B x = c at hx
    subst c
    rfl
  right_inv _ := rfl

theorem letters_bound (h : ℕ) (hb : ∀ i, 2 ^ (B i).card ≤ h ^ 32) :
    2 ^ (letters B).card ≤ h ^ 128 := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_biUnion_le)).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  have e := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul] at e
  exact e

variable [Fintype Ω]

abbrev Large := {c : Color // 5 ≤ Fintype.card (Atom B c)}

abbrev RetainedLetters := Σ c : Large B, Atom B c.val

theorem retained_card : Fintype.card (RetainedLetters B) ≤ (letters B).card := by
  rw [← Fintype.card_coe,← Fintype.card_congr (unionEquiv B)]
  exact Fintype.card_le_of_injective
    (fun a : RetainedLetters B => (⟨a.1.val,a.2⟩ : Σ c : Color, Atom B c)) (by
      rintro ⟨⟨c,hc⟩,x⟩ ⟨⟨d,hd⟩,y⟩ h
      cases h
      rfl)

theorem retained_bound (h : ℕ) (hb : ∀ i, 2 ^ (B i).card ≤ h ^ 32) :
    2 ^ Fintype.card (RetainedLetters B) ≤ h ^ 128 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (retained_card B)).trans (letters_bound B h hb)

end GI.Vector.Source.Atoms
