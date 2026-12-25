module

public import GIReduce.Algebra.Finite.Cost.Power.Aggregate

@[expose] public section

/-!
# Fixed exponents for the solvable-image transport dialogues

The base bounds each listed input separately and is at least 16.
The exponents are checked by reduction of the degree certificates.
These estimates concern the sum of named elementary requests.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Power

def combinedExponent := 864
def rowsExponent := 970

universe u v w
variable {p : ℕ} {P : Type w} [Fintype P]

theorem affine_power {n b l g A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A) (hd : Fintype.card P ≤ A)
    (hn : n ≤ A) (hw : b ≤ A) (ht : l ≤ A) (hg : g ≤ A) :
    (n+1)^30 * (4*n+2) * combinedLimit p (reserve P b l g 0 0 (4*n+2)) ≤ A^combinedExponent := by
  let B : Power.Base := ⟨A,ha⟩
  let _ := Power.small (B := B) hp
  let _ := Power.small (B := B) hd
  let _ := Power.small (B := B) hn
  let _ := Power.small (B := B) hw
  let _ := Power.small (B := B) ht
  let _ := Power.small (B := B) hg
  exact (inferInstance : Bound B ((n+1)^30 * (4*n+2) *
    combinedLimit p (reserve P b l g 0 0 (4*n+2))) combinedExponent).bound

theorem combinedBound_power {n b l g r t A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hn : n ≤ A) (hw : b ≤ A) (ht : l ≤ A) (hg : g ≤ A)
    (hr : r ≤ A) (hs : t ≤ A) :
    combinedBound p P n b l g r t ≤ A^rowsExponent := by
  let B : Power.Base := ⟨A,ha⟩
  let _ := Power.small (B := B) hp
  let _ := Power.small (B := B) hd
  let _ := Power.small (B := B) hn
  let _ := Power.small (B := B) hw
  let _ := Power.small (B := B) ht
  let _ := Power.small (B := B) hg
  let _ := Power.small (B := B) hr
  let _ := Power.small (B := B) hs
  exact (inferInstance : Bound B (leaves n * height n *
    combinedLimit p (reserve P b l g r t (height n))) rowsExponent).bound

variable [Fact p.Prime] [DecidableEq P] {N : Frame.{u,v} p P}

theorem affineCombined_power (x : Affine N) {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hw : N.width ≤ A) (ht : N.points.length ≤ A)
    (hg : N.gens.length ≤ A) : affineCombinedUnits x ≤ A ^ combinedExponent :=
  (affineCombinedUnits_bound x).trans
    (affine_power ha hp hd (N.dimension_width.trans hw) hw ht hg)

theorem combined_power (x : Rows N) {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hw : N.width ≤ A) (ht : N.points.length ≤ A)
    (hg : N.gens.length ≤ A) (hr : x.rs.length ≤ A) (hs : x.ts.length ≤ A) :
    combined x ≤ A ^ rowsExponent :=
  (combined_bound x).trans
    (combinedBound_power ha hp hd (N.dimension_width.trans hw) hw ht hg hr hs)

end GI.FiniteAlgebra.Dispatch.Cost
