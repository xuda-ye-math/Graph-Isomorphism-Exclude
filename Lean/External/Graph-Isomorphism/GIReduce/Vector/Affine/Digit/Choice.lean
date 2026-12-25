module

public import GITheory.Vector.Affine.Digit.Powers

@[expose] public section

/-!
# Computing a scalar digit from two generating lists

The division uses orders computed by sifting in the permutation cover.
Only integers through the composition bound are tested for primality.
-/

namespace GI.Vector.Affine.Digit

open Subgroup Service

variable {G A P : Type} [Group G] [Group A] [DecidableEq G]
    [Fintype P] [DecidableEq P] {d : ℕ}
    (D : Domain G P) (f : G →* A) [IsCyclic f.range] (s b : List G)

structure Cut (f : G →* A) (d : ℕ) where
  gens : List G
  lower : f.ker ≤ listGroup gens
  small : (listGroup gens).index ≤ max 1 d
  proper : listGroup gens = ⊤ → f.ker = ⊤

omit [DecidableEq G] [IsCyclic f.range] in
theorem measure (hs : listGroup s = ⊤) (hb : listGroup b = f.ker) :
    D.order s / D.order b = Nat.card f.range := by
  have : Finite G := Finite.of_injective _ D.faithful
  rw [D.order_eq,D.order_eq,hs,hb,card_top,← f.ker.index_mul_card,Nat.mul_div_cancel _ Nat.card_pos,
    index_ker]

def choose (hs : listGroup s = ⊤) (hb : listGroup b = f.ker) (h : GammaHat d f.range) :
    Cut f d := by
  have : Finite G := Finite.of_injective _ D.faithful
  let m := D.order s / D.order b
  have he : m = Nat.card f.range := measure D f s b hs hb
  if ht : m = 1 then
    exact ⟨s,by rw [hs]; exact le_top,by rw [hs,index_top]; exact le_max_left _ _,fun _ =>
      index_eq_one.mp ((index_ker f).trans (he.symm.trans ht))⟩
  else
    have hp : ∃ ℓ ∈ List.range (d+1), ℓ.Prime ∧ ℓ ∣ m := by
      obtain ⟨ℓ,hℓ,hd⟩ := Nat.exists_prime_and_dvd ht
      have hl := prime_le h hℓ (he ▸ hd)
      exact ⟨ℓ,List.mem_range.mpr (Nat.lt_succ_of_le hl),hℓ,hd⟩
    let ℓ := pick _ _ hp
    exact {
      gens := generators s b ℓ.val
      lower := by rw [generators,listGroup_append,hb]; exact le_sup_right
      small := (index f s b hs hb ℓ.property.2.1).trans
        ((Nat.le_of_lt_succ (List.mem_range.mp ℓ.property.1)).trans (le_max_right _ _))
      proper := fun e => False.elim (proper f s b hs hb ℓ.property.2.1 (he ▸ ℓ.property.2.2) e) }

end GI.Vector.Affine.Digit
