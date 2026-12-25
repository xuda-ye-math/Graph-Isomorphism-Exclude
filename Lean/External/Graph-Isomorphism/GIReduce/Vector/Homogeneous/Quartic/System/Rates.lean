module

public import GIReduce.Algebra.Finite.Cost.Power.Permutation
public import GIReduce.Algebra.Finite.Cost.Power.Rows
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Service counts for the center tests and the socle scan

The estimates count row operations and permutation-service queries.
A quotient atom computation is counted as a structural group service.
They do not charge a bit-machine implementation of those services.
-/

namespace GI.Vector.Homogeneous.Split.Expenses

open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power

/-- Compression, saturation of the operator algebra, two commutant
calculations, and Frobenius splitting of the resulting center. -/
def labels (p m w g : ℕ) :=
  g * compressionRate m m + (RowProgram.algebraUnits (w^2) (m^2) +
    (4 * RowProgram.commonUnits (w^2) (w^2) (w^2+1) +
      RowProgram.projectionUnits p (w^2) (w^2)))

/-- The orbit and the kernel use only operations on lifts. Each equality
can require two conjugations and a membership test in the denominator.
The output is compressed in the original degree. -/
def orbit (m r g t : ℕ) :=
  (orbitUnits r g + pointwiseUnits (m+r) (r+m) (m^2)) * (memberUnits m m t + 9) +
    (m^2 + (r+m)*(m+r)) * compressionRate m m

/-- A single descent tests containment, extracts one quotient atom,
cuts by its centralizer and adjoins its normal closure. -/
def step (m r g t : ℕ) :=
  (m^2 * memberUnits m m t + 1) +
    (orbit m r g t + (normalUnits m m g 1 + (2*m^2)*compressionRate m m))

/-- The final commutator rows are formed after restoring the denominator. -/
def residual (m r g t : ℕ) :=
  (m^2+1) * step m r g t +
    (5*(m^2+t)^2 + normalUnits m m g ((m^2+t)^2))

private theorem relax {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

variable {p m w r g t : ℕ} {B : Base}

theorem labels_bound (hp : p ≤ B.value) (hm : m ≤ B.value^6) (hw : w ≤ B.value^6)
    (hg : g ≤ B.value^12) : labels p m w g ≤ B.value^256 := by
  let _ := small (B := B) hp
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B w 6 := ⟨hw⟩
  let _ : Bound B g 12 := ⟨hg⟩
  unfold labels
  apply relax (B := B)
  decide

theorem orbit_bound (hm : m ≤ B.value^6) (hr : r ≤ B.value^13)
    (hg : g ≤ B.value^12) (ht : t ≤ B.value^12) :
    orbit m r g t ≤ B.value^512 := by
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B r 13 := ⟨hr⟩
  let _ : Bound B g 12 := ⟨hg⟩
  let _ : Bound B t 12 := ⟨ht⟩
  unfold orbit
  apply relax (B := B)
  decide

theorem residual_bound (hm : m ≤ B.value^6) (hr : r ≤ B.value^13)
    (hg : g ≤ B.value^12) (ht : t ≤ B.value^12) :
    residual m r g t ≤ B.value^560 := by
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B g 12 := ⟨hg⟩
  let _ : Bound B t 12 := ⟨ht⟩
  let _ : Bound B (orbit m r g t) 512 := ⟨orbit_bound hm hr hg ht⟩
  unfold residual step
  apply relax (B := B)
  decide

theorem both_bound (hp : p ≤ B.value) (hm : m ≤ B.value^6) (hw : w ≤ B.value^6)
    (hr : r ≤ B.value^13) (hg : g ≤ B.value^12) (ht : t ≤ B.value^12) :
    labels p m w t + (labels p m w (m^2) +
      (residual m r g t + t*compressionRate m m)) ≤ B.value^564 := by
  have hm' : m^2 ≤ B.value^12 := (Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B t 12 := ⟨ht⟩
  let _ : Bound B (labels p m w t) 256 := ⟨labels_bound hp hm hw ht⟩
  let _ : Bound B (labels p m w (m^2)) 256 := ⟨labels_bound hp hm hw hm'⟩
  let _ : Bound B (residual m r g t) 560 := ⟨residual_bound hm hr hg ht⟩
  apply relax (B := B)
  decide

end GI.Vector.Homogeneous.Split.Expenses
