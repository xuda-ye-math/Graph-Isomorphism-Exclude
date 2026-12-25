module

public import GITheory.Position.Batches.Mixed.Layout

@[expose] public section

/-!
# The sign and discarded-letter observations

Use one index for each letter type meeting the batch. It records the
sign on the batch part and the permutation on the complementary part
if fewer than five letters remain. Thus it has at most 48 values.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

universe v

variable {G X : Type v} {ι S : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group S] (A : Layout G X ι) (B : Finset X)

def cut : Finset ι := (B.image A.color).filter fun i => A.letter i

def tiny (i : ι) : Finset X :=
  if (A.fiber i \ B).card < 5 then A.fiber i \ B else ∅

def kept : Finset X := Bᶜ.filter fun x =>
  A.letter (A.color x) → 5 ≤ (A.fiber (A.color x) \ B).card

theorem mem_kept (x : X) :
    x ∈ A.kept B ↔ x ∉ B ∧
      (A.letter (A.color x) → 5 ≤ (A.fiber (A.color x) \ B).card) := by
  rw [kept,Finset.mem_filter,Finset.mem_compl]

theorem discarded {x : X} (hx : x ∉ B) (h : x ∉ A.kept B) :
    A.color x ∈ A.cut B ∧ x ∈ A.tiny B (A.color x) := by
  rw [mem_kept,not_and] at h
  obtain ⟨hl,hn⟩ := not_imp.mp (h hx)
  have hlt := Nat.lt_of_not_ge hn
  refine ⟨Finset.mem_filter.mpr ⟨?_,hl⟩,?_⟩
  · by_contra hm
    have he : A.fiber (A.color x) \ B = A.fiber (A.color x) := by
      ext y
      rw [Finset.mem_sdiff]
      exact and_iff_left_of_imp fun hy hy' =>
        hm (Finset.mem_image.mpr ⟨y,hy',(A.mem_fiber _ _).mp hy⟩)
    rw [he] at hlt
    exact hlt.not_ge (A.large _ hl)
  · rw [tiny,ite_eq_left hlt]
    exact Finset.mem_sdiff.mpr ⟨(A.mem_fiber _ _).mpr rfl,hx⟩

omit [DecidableEq X] in
theorem cut_card : (A.cut B).card ≤ B.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem tiny_card (i : ι) : (A.tiny B i).card ≤ 4 := by
  rw [tiny]
  split
  · omega
  · simp

abbrev Observation := (i : A.cut B) → ℤˣ × Perm (A.tiny B i.val)

theorem observation_card : Nat.card (A.Observation B) ≤ 48 ^ B.card := by
  have h (i : A.cut B) : Nat.card (ℤˣ × Perm (A.tiny B i.val)) ≤ 48 := by
    rw [Nat.card_prod,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_units_int,
      Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 (Nat.factorial_le (A.tiny_card B i.val))).trans (by decide)
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : A.cut B, (48 : ℕ) := Finset.prod_le_prod fun i _ => h i
    _ = 48 ^ (A.cut B).card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (A.cut_card B)

variable (p : S →* A.ambient) (hp : ∀ g, Stable (p g).val.outer B)

abbrev outer : S →* Perm X := (Wreath.projection G X).comp (A.action.comp p)

include hp in
theorem tiny_stable (i : ι) (g : S) : Stable (A.outer p g) (A.tiny B i) := by
  rw [tiny]
  split
  · intro x
    change (p g).val.outer x ∈ _ ↔ _
    rw [Finset.mem_sdiff,Finset.mem_sdiff,A.stable_fiber (A.color_eq (p g)) i x,hp g x]
  · exact fun _ => by simp

def observe : S →* A.Observation B :=
  MonoidHom.pi fun i =>
    (Perm.sign.comp (maskHom (A.outer p) (B ∩ A.fiber i.val)
      (fun g => (hp g).inter (A.stable_fiber (A.color_eq (p g)) _)))).prod
      (restrictPerm (A.outer p) (A.tiny B i.val) (A.tiny_stable B p hp i.val))

theorem observed_sign {g : S} (hg : g ∈ (A.observe B p hp).ker) (i : ι) (hi : A.letter i) :
    Perm.sign (mask (p g).val.outer (B ∩ A.fiber i)
      ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _))) = 1 := by
  by_cases hm : i ∈ A.cut B
  · exact congrArg Prod.fst (congrFun (MonoidHom.mem_ker.mp hg) ⟨i,hm⟩)
  · have he : mask (p g).val.outer (B ∩ A.fiber i)
        ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _)) = 1 := by
      ext x
      apply mask_out
      intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
      exact hm (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x,h₁,(A.mem_fiber _ _).mp h₂⟩,hi⟩)
    rw [he,map_one]

theorem observed_fixed {g : S} (hg : g ∈ (A.observe B p hp).ker)
    {x : X} (hx : x ∉ B) (h : x ∉ A.kept B) :
    (p g).val.outer x = x ∧ (p g).val.base x = 1 := by
  obtain ⟨hi,ht⟩ := A.discarded B hx h
  let i : A.cut B := ⟨A.color x,hi⟩
  let y : A.tiny B i.val := ⟨x,ht⟩
  have he := congrArg Prod.snd (congrFun (MonoidHom.mem_ker.mp hg) i)
  exact ⟨congrArg (fun π : Perm (A.tiny B i.val) => (π y).val) he,
    A.no_letter_base _ (Finset.mem_filter.mp hi).2⟩

end GI.Position.Batches.Mixed.Layout
