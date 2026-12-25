module

public import GIReduce.Table.Fixed.Estimates.Orbits.Build

@[expose] public section

/-!
# Operation counts for the orbit search

These are charges at the table reduction's abstract operation level.
A span pass inspects pairs of vectors and scalar-vector pairs. A closure
pass inspects triples of points and the images of pairs under generator
letters. Computation of a tagged coordinate scans all potential vectors
with two span tests per vector. The last term allows materialization of
all tagged points and the generator images on the numbered action.
-/

namespace GI.Tables.Fixed.Represented.AffineScan

def searchUnits (b l : ℕ) : ℕ := b * (b * (1 + 2*l))^2

def spanUnits (b : ℕ) : ℕ := b * (b + b^2 + b^2)

def closeUnits (b l : ℕ) : ℕ := b^2 * (b^2 * (3 + b + 2*l))

def coordUnits (b : ℕ) : ℕ := b * (2 * spanUnits b + b^2)

def runUnits (b l : ℕ) : ℕ :=
  searchUnits b l + (b + b^2) * spanUnits b + closeUnits b l +
    b * (b+l) * (coordUnits b + b^2)

variable {d k N b l : ℕ}

def units (x : ImageTask d k) (F : First x) : ℕ :=
  x.b + searchUnits x.b F.gens.length + x.b * runUnits x.b x.gens.length

theorem search_bound (hN : 2 ≤ N) (hb : b ≤ N) (hl : l ≤ N^2) :
    searchUnits b l ≤ N^11 := by
  have hm := Size.plus hN (Size.one (show 1 ≤ N by omega)) (Size.mul (Size.one hN) hl)
  have he := Size.mul (Size.one hb) hm
  rw [searchUnits,pow_two]
  exact Size.mul (Size.one hb) (Size.mul he he)

theorem run_bound (hN : 16 ≤ N) (hb : b ≤ N) (hl : l ≤ N^2) :
    runUnits b l ≤ N^14 := by
  have h : 2 ≤ N := by omega
  have h₁ := Size.one hb
  have h₂ := Nat.pow_le_pow_left hb 2
  have hs : spanUnits b ≤ N^5 :=
    Size.mul h₁ (Size.plus h (Size.plus h h₁ h₂) h₂)
  have hc : closeUnits b l ≤ N^8 :=
    Size.mul h₂ (Size.mul h₂ (Size.plus h (Size.add h (Size.one (by omega : 3 ≤ N)) h₁)
      (Size.mul (Size.one h) hl)))
  have hi : coordUnits b ≤ N^8 :=
    Size.mul h₁ (Size.plus h (Size.mul (Size.one h) hs) h₂)
  have ha := Size.plus h (search_bound h hb hl) (Size.mul (Size.plus h h₁ h₂) hs)
  have hz := Size.mul (Size.mul h₁ (Size.plus h h₁ hl)) (Size.plus h hi h₂)
  exact Size.plus h (Size.plus h ha hc) hz

theorem units_bound (x : ImageTask d k) (F : First x) : units x F ≤ x.N^16 := by
  have h := le_trans (by decide : 2 ≤ 16) x.min_size
  have hb := Nat.pow_le_pow_left x.rows 2
  have hs := search_bound h x.rows (F.length.trans hb)
  have hr := run_bound x.min_size x.rows (x.length.trans hb)
  exact Size.plus h (Size.plus h (Size.one x.rows) hs) (Size.mul (Size.one x.rows) hr)

end GI.Tables.Fixed.Represented.AffineScan
