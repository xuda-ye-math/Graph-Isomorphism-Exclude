module

public import GITheory.Group.Height.Outer.Geck.Small.Generators
public import GITheory.Group.Height.Outer.Geck.Small.Order
public import GITheory.Group.Height.Outer.Local

@[expose] public section

/-!
# Outer height for small coefficient fields

Combining the Bruhat order bound with the generator lists gives a
bound on the binary logarithm of the full automorphism group. This
allows up to 256 elements per root field for rank eight and 240 roots.
A second specialization allows fields of order up to 2^15 for rank
six and 72 roots.
-/

namespace GI.Geck.Bruhat.Datum

open GI.Simple GI.Height GI.Height.OuterBudget

variable {G : Type} {I : Type*} [Group G] [Finite G] [Finite I] (D : Datum G I)

theorem small_aut_order {q n k r : ℕ} (cells : D.Cells)
    (hk : ∀ t : D.N, D.σ t = 1 → t.val ∈ D.H)
    (gen : D.Generated) (hx : ∀ i, Nat.card (D.X i) ≤ q)
    (hu : Nat.card D.U ≤ q^n) (ht : Nat.card D.H ≤ q^n)
    (hi : Nat.card I ≤ n) (hr : Nat.card D.simple ≤ r)
    (hn : n ≤ 256) (hq : q ≤ 2^k) :
    Nat.card (MulAut G) ≤ 2 ^ (n * (3*k+8) * (r*(2*k))) := by
  have ho := D.small_order cells hk hu ht hi hn hq
  rw [pow_mul]
  exact (D.small_aut_power gen (fun i => (hx i).trans hq) hr).trans
    (Nat.pow_le_pow_left ho _)

theorem low_small_of_cells {q n k r : ℕ} (cells : D.Cells)
    (hk : ∀ t : D.N, D.σ t = 1 → t.val ∈ D.H)
    (gen : D.Generated) (hx : ∀ i, Nat.card (D.X i) ≤ q)
    (hu : Nat.card D.U ≤ q^n) (ht : Nat.card D.H ≤ q^n)
    (hi : Nat.card I ≤ n) (hr : Nat.card D.simple ≤ r)
    (hn : n ≤ 256) (hq : q ≤ 2^k)
    (budget : n * (3*k+8) * (r*(2*k)) ≤ 2^20) : Low G := by
  have h := D.small_aut_order cells hk gen hx hu ht hi hr hn hq
  have he : Nat.card (Outer G) ≤ Nat.card (MulAut G) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner G))
  have hl := Nat.log_mono_right (b := 2) (he.trans h)
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  apply Low.of_order
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left multiplier (hl.trans budget)) 2).trans
    ((show (multiplier * 2^20)^2 ≤ 256 * 2^64 by decide).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _)))

variable {F : I → Type*} [∀ i, Field (F i)] (h : D.Laws) (gen : D.Generated)
    (w : RootWeights D.H D.X F) {q : ℕ} (hx : ∀ i, Nat.card (F i) ≤ q)

include h gen w hx

theorem low_small (hu : Nat.card D.U ≤ q^240) (ht : Nat.card D.H ≤ q^240)
    (hi : Nat.card I ≤ 240) (hr : Nat.card D.simple ≤ 8) (hq : q ≤ 256) : Low G :=
  D.low_small_of_cells (k := 8) (D.cells h gen) (fun t => (h.kernel t).mp) gen
    (fun i => (w.card_root i).le.trans (hx i)) hu ht hi hr (by decide) hq (by decide)

theorem low_small_diagram (hu : Nat.card D.U ≤ q^72) (ht : Nat.card D.H ≤ q^72)
    (hi : Nat.card I ≤ 72) (hr : Nat.card D.simple ≤ 6) (hq : q ≤ 2^15) : Low G :=
  D.low_small_of_cells (D.cells h gen) (fun t => (h.kernel t).mp) gen
    (fun i => (w.card_root i).le.trans (hx i)) hu ht hi hr (by decide) hq (by decide)

end GI.Geck.Bruhat.Datum
