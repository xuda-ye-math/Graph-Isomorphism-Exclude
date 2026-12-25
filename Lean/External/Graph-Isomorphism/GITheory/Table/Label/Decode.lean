module

public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# Computing the letter permutation of an alternating automorphism

For each candidate image of one letter, compare the fixed-point tests
of the triples of letters. These distinguish all letters. Relabeling
by the unique conjugating permutation passes every test. Both that
permutation and its inverse are recovered by finite searches.
-/

namespace GI.Tables.Label.Decode

open Equiv GI.Alternating

variable {v : ℕ} (hv : 7 ≤ v)

abbrev Alt (v : ℕ) := alternatingGroup (Fin v)

def cycle (x y z : Fin v) : Alt v :=
  if h : x ≠ y ∧ x ≠ z ∧ y ≠ z then
    ⟨_,(Perm.isThreeCycle_swap_mul_swap_same h.1 h.2.1 h.2.2).mem_alternatingGroup⟩
  else 1

include hv in
theorem distinguish {x y : Fin v} (hne : x ≠ y) :
    ∃ a b, (cycle y a b).val x = x ∧ (cycle y a b).val y ≠ y := by
  let s := (Finset.univ.erase x).erase y
  have hs : 1 < s.card := by
    have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [show s = _ from rfl, Finset.card_erase_of_mem hy,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hay,ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hby,hb⟩ := Finset.mem_erase.mp hb
  have hax := (Finset.mem_erase.mp ha).1
  have hbx := (Finset.mem_erase.mp hb).1
  refine ⟨a,b,?_⟩
  rw [cycle,dite_eq_left ⟨hay.symm,hby.symm,hab⟩]
  simp [swap_apply_def,hne,hax.symm,hbx.symm,hby,hab.symm]

def fits (u : MulAut (Alt v)) (x y : Fin v) : Prop :=
  ∀ a b c, (cycle a b c).val x = x ↔ (u (cycle a b c)).val y = y

instance (u : MulAut (Alt v)) (x y : Fin v) : Decidable (fits u x y) := by
  unfold fits
  infer_instance

def image (u : MulAut (Alt v)) (x : Fin v) :=
  ((List.finRange v).find? fun y => decide (fits u x y)).getD x

include hv in
theorem image_conj (f : Perm (Fin v)) (x : Fin v) :
    image (MulAut.conjNormal f) x = f x := by
  let u : MulAut (Alt v) := MulAut.conjNormal f
  have hf (y : Fin v) : Corresponds u y (f y) := by
    unfold u Alt
    rw [conjugation_eq]
    exact of_relabel f y
  have hh : fits u x (f x) := fun _ _ _ => hf _ _
  change ((List.finRange v).find? (fun y => decide (fits u x y))).getD x = f x
  cases he : (List.finRange v).find? (fun y => decide (fits u x y)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp he _ (List.mem_finRange _) (decide_eq_true hh))
  | some y =>
    have hy := List.find?_some he
    have hm : fits u x y := of_decide_eq_true hy
    change y = f x
    obtain ⟨z,rfl⟩ := f.surjective y
    by_contra hne
    obtain ⟨a,b,ha,hb⟩ := distinguish hv (show x ≠ z from fun h => hne (congrArg f h.symm))
    exact hb ((hf z _).mpr ((hm _ _ _).mp ha))

def perm (u : MulAut (Alt v)) : Perm (Fin v) where
  toFun := image u
  invFun := image u⁻¹
  left_inv x := by
    obtain ⟨f,rfl⟩ := (conjugation_bijective
      (show 7 ≤ Nat.card (Fin v) by rwa [Nat.card_fin])).2 u
    rw [← map_inv,image_conj hv,image_conj hv]
    exact f.symm_apply_apply x
  right_inv x := by
    obtain ⟨f,rfl⟩ := (conjugation_bijective
      (show 7 ≤ Nat.card (Fin v) by rwa [Nat.card_fin])).2 u
    rw [← map_inv,image_conj hv,image_conj hv]
    exact f.apply_symm_apply x

theorem perm_conj (f : Perm (Fin v)) : perm hv (MulAut.conjNormal f) = f :=
  Perm.ext (image_conj hv f)

theorem right (u : MulAut (Alt v)) : MulAut.conjNormal (perm hv u) = u := by
  obtain ⟨f,rfl⟩ := (conjugation_bijective
    (show 7 ≤ Nat.card (Fin v) by rwa [Nat.card_fin])).2 u
  rw [perm_conj]

def decode : MulAut (Alt v) →* Perm (Fin v) where
  toFun := perm hv
  map_one' := by
    rw [← (MulAut.conjNormal (H := Alt v)).map_one,perm_conj]
  map_mul' u w := by
    apply (conjugation_bijective (show 7 ≤ Nat.card (Fin v) by rwa [Nat.card_fin])).1
    rw [map_mul,right,right,right]

theorem decode_conj (f : Perm (Fin v)) : decode hv (MulAut.conjNormal f) = f :=
  perm_conj hv f

end GI.Tables.Label.Decode
