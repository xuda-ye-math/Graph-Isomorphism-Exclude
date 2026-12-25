module

public import GIReduce.Bound.Small.Local
public import GIReduce.Table.Primitive.Scale

@[expose] public section

/-!
# Reserves for bounded coset and position searches

The count uses sifts and operations on encoded points at a packet
power. For a bisection, a node spreads over a subset orbit. For a
single position, it spreads over a pair of anchors. In either case the
prescribed scale covers the full orbit domain, the two input lists
and the compressed generator lengths. The square factor allows an
orbit and one-letter corrections in every branch of the spread. The
number of visits is bounded by the equalizer theorem.
-/

namespace GI.Faithful.SmallWork

open GI.Tables

variable {B s d m : ℕ}

def scan (B e : ℕ) := 8 * B^2 * Bounded.reserve B (B^3) * B^e

def full (B e visits : ℕ) := (visits+1) * scan (B^8) e

def exponent (e : ℕ) := 7 + 8 * (19+e)

theorem scan_bound (hB : 16 ≤ B) (e : ℕ) : scan B e ≤ B^(19+e) := by
  have h := PrimitiveCost.reserve (show 2 ≤ B by omega) (le_refl B) (le_refl (B^3))
  exact Size.mul (Size.mul (Size.mul (Size.one (show 8 ≤ B by omega)) (le_refl (B^2))) h)
    (le_refl (B^e))

theorem full_bound (hB : 16 ≤ B) (e : ℕ) (hv : m ≤ B^6) :
    full B e m ≤ B^exponent e := by
  have hh : 16 ≤ B^8 := hB.trans (Nat.le_self_pow (by decide) _)
  have hr := scan_bound hh e
  rw [← pow_mul] at hr
  exact Size.mul (Size.plus (by omega : 2 ≤ B) hv (Size.one (by omega : 1 ≤ B))) hr

theorem combined (hB : 16 ≤ B) (e : ℕ) (hv : m ≤ B^6) :
    scan B e + full B e m ≤ B^(exponent e + 1) := by
  have hh : 2 ≤ B := by omega
  exact Size.add hh (Size.up hh (scan_bound hB e) (by unfold exponent; omega)) (full_bound hB e hv)

theorem scans {G : Type} [Group G] (a b : GeneratorCoset G)
    (ha : a.generators.length ≤ B^2) (hb : b.generators.length ≤ B^2) (hB : 16 ≤ B) :
    Bounded.reserve B a.generators.length + Bounded.reserve B b.generators.length ≤ scan B 0 := by
  have h : 2 ≤ B := by omega
  have he : 2 ≤ 8 * B^2 := le_trans (by decide : 2 ≤ 8)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  rw [scan,pow_zero,mul_one]
  apply le_trans _ (Nat.mul_le_mul_right _ he)
  rw [two_mul]
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;> apply Bounded.scan_mono
  · exact Size.up h ha (by decide)
  exact Size.up h hb (by decide)

theorem anchor_sizes (hB : 16 ≤ B) (hs : s ≤ B^3) (hd : 2^d ≤ B) :
    2^d ≤ B^8 ∧ s*s ≤ B^8 ∧ (s+s)^2 ≤ B^8 := by
  have h : 2 ≤ B := by omega
  have he := Size.add h hs hs
  exact ⟨Size.up h (Size.one hd) (by decide),Size.up h (Size.mul hs hs) (by decide),
    by rw [sq]; exact Size.mul he he⟩

end GI.Faithful.SmallWork
