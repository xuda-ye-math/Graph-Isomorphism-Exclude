module

public import GITheory.Table.Label.Transversal
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# Stabilizing half of a finite invariant set

For a subset of an invariant set of size z, every image seen during
orbit search lies in a power set of size 2^z. Stabilizing a half
leaves two pieces of size at most ⌈z/2⌉. Splitting an already invariant
half is allowed and has index one.
-/

namespace GI.Tables.Label

open GI.Sift

variable {H : Type} [Group H] {n : ℕ} {ρ : RightAction H (Fin n)}
    {M : Subgroup H} {A B : Finset (Fin n)}

theorem Preserves.capped (h : Preserves ρ M A) (m : Name M) (hb : B ⊆ A) :
    Capped m (Subset.action ρ) B (2 ^ A.card) := by
  intro i
  rw [← Finset.card_powerset]
  apply Finset.card_le_card
  intro C hc
  obtain ⟨g,hg,rfl⟩ := (mem_reached _ _ _).mp hc
  apply Finset.mem_powerset.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (Subset.mem_act ρ).mp hy
  exact h.act_mem (hb hx) (m.generated ▸ stages_inside _ _ _ _ _ hg)

structure Cut (A : Finset (Fin n)) where
  part : Finset (Fin n)
  sub : part ⊆ A
  first : 1 ≤ part.card
  last : 1 ≤ (A \ part).card

namespace Cut

variable (u : Cut A)

theorem first_lt : u.part.card < A.card := by
  have hh := u.last
  rw [Finset.card_sdiff_of_subset u.sub] at hh
  omega

theorem last_lt : (A \ u.part).card < A.card := by
  rw [Finset.card_sdiff_of_subset u.sub]
  have := u.first
  have := u.first_lt
  omega

variable (d : Subset.Domain (Fin n)) (ha : 2 ≤ A.card)

def half : Cut A :=
  let B := d.first A (A.card / 2)
  let hb := d.first_subset A (A.card / 2)
  let he : B.card = A.card / 2 := d.first_card A (Nat.div_le_self _ _)
  ⟨B,hb,by omega,by rw [Finset.card_sdiff_of_subset hb,he]; omega⟩

theorem half_first : (half d ha).part.card = A.card / 2 :=
  d.first_card A (Nat.div_le_self _ _)

theorem half_last : (A \ (half d ha).part).card = A.card - A.card / 2 := by
  rw [Finset.card_sdiff_of_subset (half d ha).sub,half_first]

include ha in
theorem half_pay (u : ℕ) :
    2 ^ A.card * 2 ^ (3 * ((A.card - A.card / 2) - 1) + u) ≤ 2 ^ (3 * (A.card - 1) + u) := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cut

end GI.Tables.Label
