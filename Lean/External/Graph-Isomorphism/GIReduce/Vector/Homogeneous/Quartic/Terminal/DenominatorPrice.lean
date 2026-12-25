module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Denominator
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.LinearPrice

@[expose] public section

/-!
# Charging the invisible subgroup computation

The core cost starts with the compressed top-kernel generators.
The full charge also reads and compresses every supplied root.
This last pass needs the input length bound, even if an arbitrary
number of duplicates are present.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram GI.Vector.Homogeneous.Terminal
open GI.Tables GI.Bound GI.Quartic

set_option exponentiation.threshold 32768

variable {p d u w v n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

def denominatorPrice : Monomial := ⟨26717,26717⟩

def denominatorCost :=
  let m := Fintype.card P
  Radical.Linear.units (N.restrict A.compactRoots) + m^2 * compressionRate m m

theorem denominator_priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    A.denominatorCost ≤ denominatorPrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_⟩ := Radical.envelope hd hn.large
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have h := Radical.widen hn hnw
  have hl := (Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm
  have hc := Radical.compression hw h.degree
  have he := Radical.Linear.priced _ hd (Radical.restrict hn _ A.compactRoots_bound)
  rw [denominatorPrice,Monomial.eval,← mul_pow]
  exact Size.plus h₂ he (Size.mul hl hc)

def readCost := A.roots.length * compressionRate (Fintype.card P) (Fintype.card P)

theorem readRoots :
    Computes N.π (compress N.domain.points A.roots) A.compactRoots A.readCost :=
  Radical.compact N A.roots

def denominatorFullPrice : Monomial := ⟨26718,26718⟩

theorem denominator_full_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.readCost + A.denominatorCost ≤ denominatorFullPrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_⟩ := Radical.envelope hd hn.large
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have he := A.denominator_priced hd hn
  rw [denominatorPrice,Monomial.eval,← mul_pow] at he
  have hr' := hr.trans (Nat.pow_le_pow_left hnw 12)
  have hc := Radical.compression hw (Radical.widen hn hnw).degree
  rw [denominatorFullPrice,Monomial.eval,← mul_pow]
  exact Size.plus h₂ (Size.mul hr' hc) he

end GI.Vector.Homogeneous.Relative
