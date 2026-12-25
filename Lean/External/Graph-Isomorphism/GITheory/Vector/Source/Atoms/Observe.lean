module

public import GITheory.Vector.Source.Atoms.Formal

@[expose] public section

/-!
# Bounded observations and the retained kernel

On an atom of size at least five observe only the sign. On a smaller
atom observe its entire permutation. One further sign accounts for the
complement. Each atom therefore has at most 24 observable values.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω))

def display (c : Color) : Perm (Atom B c) →* ℤˣ × Perm (Atom B c) :=
  if 5 ≤ Fintype.card (Atom B c) then Perm.sign.prod 1 else
    (1 : Perm (Atom B c) →* ℤˣ).prod (MonoidHom.id _)

theorem display_order (c : Color) : Nat.card (display B c).range ≤ 24 := by
  by_cases h : 5 ≤ Fintype.card (Atom B c)
  · have hinj : Function.Injective (fun x : (display B c).range => x.val.1) := by
      rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ he
      apply Subtype.ext
      refine Prod.ext he ?_
      rw [display,ite_eq_left h]
      rfl
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [Nat.card_eq_fintype_card,Fintype.card_units_int]
    decide
  · refine (Nat.card_le_card_of_surjective _ (display B c).rangeRestrict_surjective).trans ?_
    rw [Nat.card_perm,Nat.card_eq_fintype_card]
    exact (Nat.factorial_le (show Fintype.card (Atom B c) ≤ 4 by omega)).trans (by decide)

theorem display_ker (c : Color) (g : Perm (Atom B c)) :
    (display B c).rangeRestrict g = 1 ↔
      (5 ≤ Fintype.card (Atom B c) → Perm.sign g = 1) ∧
      (¬ 5 ≤ Fintype.card (Atom B c) → g = 1) := by
  rw [Subtype.ext_iff]
  change display B c g = 1 ↔ _
  by_cases h : 5 ≤ Fintype.card (Atom B c) <;> simp [display,h,Prod.ext_iff]

abbrev Signal := (∀ c, (display B c).range) × ℤˣ

def observe : formal B J →* Signal B where
  toFun g := (fun c => (display B c).rangeRestrict (g.val.1 c),g.val.2)
  map_one' := Prod.ext (funext fun c => map_one (display B c).rangeRestrict) rfl
  map_mul' _ _ := Prod.ext (funext fun c => map_mul (display B c).rangeRestrict _ _) rfl

theorem signal_order : Nat.card (Signal B) ≤ 2 ^ 70 := by
  rw [Nat.card_prod,Nat.card_pi,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  have hh := Finset.prod_le_prod (s := Finset.univ) (fun c _ => display_order B c)
  rw [Finset.prod_const,Finset.card_univ,card_color] at hh
  exact (Nat.mul_le_mul_right 2 hh).trans (by decide)

abbrev retained := (observe B J).ker

theorem retained_index : (retained B J).index ≤ 2 ^ 70 := by
  rw [retained,Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans (signal_order B)

theorem mem_retained (g : formal B J) :
    g ∈ retained B J ↔ g.val.2 = 1 ∧
      (∀ c, 5 ≤ Fintype.card (Atom B c) → Perm.sign (g.val.1 c) = 1) ∧
      (∀ c, ¬ 5 ≤ Fintype.card (Atom B c) → g.val.1 c = 1) := by
  rw [retained,MonoidHom.mem_ker,Prod.ext_iff]
  constructor
  · rintro ⟨h,hs⟩
    exact ⟨hs,fun c => ((display_ker B c _).mp (congrFun h c)).1,
      fun c => ((display_ker B c _).mp (congrFun h c)).2⟩
  · rintro ⟨hs,hl,ht⟩
    exact ⟨funext fun c => (display_ker B c _).mpr ⟨hl c,ht c⟩,hs⟩

/-- No enumeration of the formal group is needed to test a word. -/
def accepted (g : formal B J) : Bool :=
  decide (g.val.2 = 1 ∧
    (∀ c, 5 ≤ Fintype.card (Atom B c) → Perm.sign (g.val.1 c) = 1) ∧
    (∀ c, ¬ 5 ≤ Fintype.card (Atom B c) → ∀ x, g.val.1 c x = x))

theorem accepted_iff (g : formal B J) : accepted B J g = true ↔ g ∈ retained B J := by
  rw [accepted,decide_eq_true_iff,mem_retained]
  simp only [Perm.ext_iff,Perm.one_apply]

end GI.Vector.Source.Atoms
