module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.OrbitCost
public import GIReduce.Vector.Homogeneous.Quartic.System.Price
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Price

@[expose] public section

/-!
# Work reserved for one class-two extension

Count both sequences of bounded stabilizers and the descending series.
The descending search may recompute the list for every tested position.
Each normal closure uses the original ambient generators. Membership and
compression use the faithful permutation domain. The radical charge is
multiplied by the rate of a matrix comparison in the given coordinates.
-/

namespace GI.Vector.Homogeneous.Relative.CoreRates

open GI.Quartic GI.Bound GI.Tables.Bounded GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power GI.Vector.Homogeneous.Terminal.Radical

def matrix (w : ℕ) := 9*(w+1)^6

def orbits (m w cap : ℕ) :=
  m^2 * fixReserve cap (matrix w) (compressionRate m m) (m^2)

def brackets (m g : ℕ) :=
  (m^2+2) * (m^2*derivedRate m m g + m^2*memberUnits m m (m^2)) +
    (2*m^2)*compressionRate m m

def stage (d m w u g r : ℕ) :=
  (orbits m w (u^5) + orbits m w (u^2)) +
    (brackets m g + (computeCost d m * matrix w + (r+m^2)*compressionRate m m))

private theorem relax {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

variable {B : Base} {d m w u g r cap : ℕ}

theorem orbits_le (hm : m ≤ B.value^6) (hw : w ≤ B.value^6) (hc : cap ≤ B.value^30) :
    orbits m w cap ≤ B.value^512 := by
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B w 6 := ⟨hw⟩
  let _ : Bound B cap 30 := ⟨hc⟩
  unfold orbits fixReserve matrix GI.Tables.Bounded.reserve GI.Tables.Bounded.scan
  apply relax (B := B)
  decide

theorem brackets_le (hm : m ≤ B.value^6) (hg : g ≤ B.value^12) :
    brackets m g ≤ B.value^512 := by
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B g 12 := ⟨hg⟩
  unfold brackets
  apply relax (B := B)
  decide

theorem stage_le (hm : m ≤ B.value^6) (hw : w ≤ B.value^6) (hu : u ≤ B.value^6)
    (hg : g ≤ B.value^12) (hr : r ≤ B.value^12)
    (ha : computeCost d m ≤ B.value^320) :
    stage d m w u g r ≤ B.value^520 := by
  have he : u^5 ≤ B.value^30 := (Nat.pow_le_pow_left hu _).trans_eq (pow_mul _ 6 5).symm
  have hi : u^2 ≤ B.value^30 :=
    ((Nat.pow_le_pow_left hu _).trans_eq (pow_mul _ 6 2).symm).trans
      (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) (by decide))
  let _ : Bound B m 6 := ⟨hm⟩
  let _ : Bound B w 6 := ⟨hw⟩
  let _ : Bound B r 12 := ⟨hr⟩
  let _ : Bound B (orbits m w (u^5)) 512 := ⟨orbits_le hm hw he⟩
  let _ : Bound B (orbits m w (u^2)) 512 := ⟨orbits_le hm hw hi⟩
  let _ : Bound B (brackets m g) 512 := ⟨brackets_le hm hg⟩
  let _ : Bound B (computeCost d m) 320 := ⟨ha⟩
  unfold stage matrix
  apply relax (B := B)
  decide

end GI.Vector.Homogeneous.Relative.CoreRates
