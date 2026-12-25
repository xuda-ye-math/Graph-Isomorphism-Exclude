module

public import GIMachine.Quartic.Affine.Nonunit.Selection
public import GIReduce.Algebra.Finite.Nonunit.Run

@[expose] public section

/-!
# Splitting the nonunit procedure at the field continuation

The coordinates determine the field inverse. The domain proof and the
proof of self-centralization only certify which formulas can be used.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra
open GI.FiniteAlgebra.Nonunit (Result full_field fieldStructure zero_iff twisted terminal
  commutative degree full_iff self_centralizing)
open scoped IsMulCommutative

variable {p n e : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [Algebra (ZMod p) A]
    [Finite A] [Nontrivial A] [Ring B] [Algebra (ZMod p) B] [Nontrivial B]
    (φ : A →ₐ[ZMod p] B) (b : Basis (Fin n) (ZMod p) B)
    (c : Basis (Fin e) (ZMod p) A)

def SelfCentralizing : Prop := ∀ x, (∀ z, x * φ z = φ z * x) → x ∈ φ.range

def fieldBranch [Finite B] (hs : e = n ↔ Function.Surjective φ)
    (hm : SelfCentralizing φ) (hd : IsDomain A) : Result B := by
  have hf := Finite.isField_of_domain A
  by_cases he : e = n
  · exact .field (full_field φ.toRingHom (hs.mp he) hf)
  · let _ : Field A := fieldStructure (Coordinates.fromBasis c) hf
    let _ := (Coordinates.fromBasis c).decEq
    let z := twisted φ (Coordinates.fromBasis b) c
      (fun x hx => hm x ((zero_iff φ x).mp hx)) (fun h => he (hs.mpr h))
    exact .found z.val z.property.1 z.property.2

omit [Nontrivial B] in
theorem terminal_center [IsMulCommutative (terminal b)] :
    SelfCentralizing (A := terminal b) (B := B) (p := p) (terminal b).val := by
  intro x hx
  rw [Subalgebra.range_val]
  exact self_centralizing b x hx

theorem run_eq [Finite B] [IsMulCommutative (terminal b)] :
    GI.FiniteAlgebra.Nonunit.run b =
      GI.FiniteAlgebra.Nonunit.inspect (terminal b).val
        (Coordinates.fromBasis (GI.FiniteAlgebra.Nonunit.basis b))
        (fun _ _ => Subtype.ext_iff.mpr)
        (fieldBranch (terminal b).val b (GI.FiniteAlgebra.Nonunit.basis b) (full_iff b)
          (terminal_center b)) := rfl

end GI.RAM.Quartic.Nonunit
