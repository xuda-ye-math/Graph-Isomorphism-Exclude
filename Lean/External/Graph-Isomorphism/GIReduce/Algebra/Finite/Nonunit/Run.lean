module

public import GIReduce.Algebra.Finite.Nonunit.Center
public import GIReduce.Algebra.Finite.Nonunit.Field
public import GIReduce.Algebra.Finite.Nonunit.Twisted

@[expose] public section

/-!
# The nonzero nonunit algorithm

No semisimplicity or precomputed matrix decomposition is required.
From an arbitrary prime-field basis of a nonzero finite algebra, either
certify that the algebra is a field or compute a nonzero singular element.
-/

noncomputable section

namespace GI.FiniteAlgebra.Nonunit

open Module
open scoped IsMulCommutative

variable {B : Type*} [Ring B] [Nontrivial B] {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]
  (b : Basis (Fin n) (ZMod p) B)

def run : Result B := by
  let _ := Module.Finite.of_basis b
  have : Finite B := Module.finite_of_finite (ZMod p)
  let S := terminal b
  let d := Coordinates.fromBasis (basis b)
  have : IsMulCommutative S := commutative b
  apply inspect S.val d (fun _ _ => Subtype.ext_iff.mpr)
  intro ha
  have hf := Finite.isField_of_domain S
  by_cases he : degree b = n
  · exact .field (full_field S.val.toRingHom ((full_iff b).mp he) hf)
  · let _ : Field S := fieldStructure d hf
    let _ := d.decEq
    have hm : Maximal S.val := by
      intro x hx
      have h := self_centralizing b x ((zero_iff S.val x).mp hx)
      rw [Subalgebra.range_val]
      exact h
    let z := twisted S.val (Coordinates.fromBasis b) (basis b) hm
      (fun h => he ((full_iff b).mpr h))
    exact .found z.val z.property.1 z.property.2

end GI.FiniteAlgebra.Nonunit
