module

public import GIReduce.Table.Fixed.Coordinates.Recognize
public import GIReduce.Table.Fixed.Joint.Locator

@[expose] public section

/-!
# Work units for recovering simple coordinates

One search obtains the seed and at most one search obtains a three-cycle.
The remaining charge accounts for the factor orbit and the paired
generator lists, the small order listing when used, and the triple
comparisons in the natural branch. These are permutation operation
charges. The realization of a charged operation on tapes is separate.
-/

namespace GI.Tables.Fixed

open GI.Bound GI.Simple GI.Tables.Fixed.Recognition

variable {d a b s N : ℕ}

def Recognition.Finder.Priced (D : Finder d) (r : Rates) :=
  ∀ {A T : Type} [Group A] [Group T] {s : ℕ} (z : Recognition.Presentation s d A T) (N : ℕ),
    16 ≤ N → s + 1 ≤ N → (D.find z).2 ≤ r.localPrice.work.eval (Scales.mk d).P N

namespace Joint.Section.Seed

variable {H : Type} [Group H] {x : Section d s H} (w : x.Seed)

def extent (a b : ℕ) :=
  ((s ^ 2 * s ^ 2 + 3 * s ^ 2) + 1) +
    (min w.order ((Scales.mk d).P ^ sparseExponent a b) + (d + 1) ^ 6)

theorem paired (i : w.Index) : (w.copies.swapped i).length ≤ w.extent a b :=
  (w.pair_length i).trans ((Nat.le_succ _).trans (Nat.le_add_right _ _))

theorem listing (hs : w.order ≤ (Scales.mk d).P ^ sparseExponent a b) :
    w.order ≤ w.extent a b := by
  rw [extent,min_eq_left hs]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)

theorem triples {T : Type} [Group T] [DecidableEq T] (z : Sample T d) :
    z.pairs.length * (z.triples.length * z.triples.length) ≤ (w.extent a b) ^ 2 := by
  have hf : d ^ 6 ≤ w.extent a b :=
    (Nat.pow_le_pow_left (Nat.le_succ d) 6).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  rw [pow_two]
  exact Nat.mul_le_mul (z.pair_bound.trans hf) ((Nat.mul_le_mul z.length z.length).trans
    (by rw [← Nat.pow_add]; exact hf))

def cap (a b : ℕ) : Monomial :=
  (Monomial.mk 0 6).plus ((Monomial.mk (sparseExponent a b) 0).plus ⟨6,0⟩)

theorem extent_bound (hn : 16 ≤ N) (hs : s + 1 ≤ N) :
    w.extent a b ≤ (cap a b).eval (Scales.mk d).P N := by
  have h₂ : 2 ≤ N := by omega
  have hp := (Scales.mk d).P_pos
  have h : s ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hu : s ^ 2 * s ^ 2 ≤ N ^ 4 := Size.mul h h
  have hv : 3 * s ^ 2 ≤ N ^ 3 := Size.mul (Size.one (by omega : 3 ≤ N)) h
  have hw : s ^ 2 * s ^ 2 + 3 * s ^ 2 + 1 ≤ N ^ 6 :=
    Size.plus h₂ (Size.plus h₂ hu hv) (Size.one (show 1 ≤ N by omega))
  have hd : d + 1 ≤ (Scales.mk d).P := (Nat.le_succ _).trans (Scales.mk d).degree_le_P
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  apply Nat.add_le_add (by simpa [Monomial.eval] using hw)
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  simp only [Monomial.eval,pow_zero,mul_one]
  exact Nat.add_le_add (min_le_right _ _) (Nat.pow_le_pow_left hd 6)

def preparation (w : x.Seed) (a b : ℕ) (r : Rates) :=
  (w.extent a b ^ 12) * (s + 1) ^ r.operation

def extra (a b : ℕ) (r : Rates) :=
  (PrimitiveCost.power (cap a b) 12).product ⟨0,r.operation⟩

theorem preparation_bound (r : Rates) (hn : 16 ≤ N) (hs : s + 1 ≤ N) :
    w.preparation a b r ≤ (extra a b r).eval (Scales.mk d).P N := by
  rw [extra,Monomial.product_eval,PrimitiveCost.power_eval]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (w.extent_bound hn hs) _)
    (by simpa [Monomial.eval] using Nat.pow_le_pow_left hs r.operation)

theorem identify_bound (hd : 5 ≤ d) (bound : SmallPresentations.{0} d (Scales.mk d).P a b)
    (D : Finder d) (r : Rates) (hp : D.Priced r) (hn : 16 ≤ N) (hs : s + 1 ≤ N) :
    (w.identify hd bound D).2 ≤ r.localPrice.work.eval (Scales.mk d).P N := by
  unfold identify
  split
  · exact Nat.zero_le _
  · exact hp _ N hn hs

end Joint.Section.Seed

end GI.Tables.Fixed
