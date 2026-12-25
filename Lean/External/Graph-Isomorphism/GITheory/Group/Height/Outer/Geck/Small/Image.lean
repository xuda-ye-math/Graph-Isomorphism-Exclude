module

public import GITheory.Group.Height.Outer.Geck.Small.Height

@[expose] public section

/-!
# Automorphisms of arbitrary finite images

The Bruhat group and its quotient may live in different universes.
Mapping the short generator list and comparing orders accounts for
both losses. No restriction on the kernel is needed.
-/

namespace GI.Geck.Bruhat.Datum

open GI.Simple GI.Height GI.Height.OuterBudget

variable {G I : Type*} [Group G] [Finite G] [Finite I] (D : Datum G I)
    {q n k r : ℕ} (cells : D.Cells) (hk : ∀ t : D.N, D.σ t = 1 → t.val ∈ D.H)
    (gen : D.Generated) (hx : ∀ i, Nat.card (D.X i) ≤ q)
    (hu : Nat.card D.U ≤ q^n) (ht : Nat.card D.H ≤ q^n)
    (hi : Nat.card I ≤ n) (hr : Nat.card D.simple ≤ r)
    (hn : n ≤ 256) (hq : q ≤ 2^k)

include cells hk gen hx hu ht hi hr hn hq

theorem small_image_aut {T : Type*} [Group T] [Finite T]
    (f : G →* T) (hf : Function.Surjective f) :
    Nat.card (MulAut T) ≤ 2 ^ (n * (3*k+8) * (r*(2*k))) := by
  obtain ⟨xs,hs,hl⟩ := D.small_generators gen (fun i => (hx i).trans hq)
  have hs' : listGroup (xs.map f) = ⊤ := by
    rw [listGroup_map,hs,Subgroup.map_top_of_surjective _ hf]
  have hl' : (xs.map f).length ≤ r*(2*k) := by
    rw [List.length_map]
    exact hl.trans (Nat.mul_le_mul_right _ hr)
  have ho := (Nat.card_le_card_of_surjective _ hf).trans (D.small_order cells hk hu ht hi hn hq)
  rw [pow_mul]
  exact (aut_generators _ hs' hl').trans (Nat.pow_le_pow_left ho _)

theorem low_small_image {T : Type} [Group T] [Finite T]
    (budget : n * (3*k+8) * (r*(2*k)) ≤ 2^20)
    (f : G →* T) (hf : Function.Surjective f) : Low T := by
  have h := D.small_image_aut cells hk gen hx hu ht hi hr hn hq f hf
  have he : Nat.card (Outer T) ≤ Nat.card (MulAut T) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner T))
  have hl := Nat.log_mono_right (b := 2) (he.trans h)
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  apply Low.of_order
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left multiplier (hl.trans budget)) 2).trans
    ((show (multiplier * 2^20)^2 ≤ 256 * 2^64 by decide).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _)))

end GI.Geck.Bruhat.Datum
