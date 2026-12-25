module

public import GIReduce.Algebra.Finite.Cost.Preimage.Prepared
public import GIReduce.Algebra.Finite.Scalar.Service

@[expose] public section

/-!
# The scalar terminal calls

The target operator may lie outside the linear image. Bound its
stabilizer power using the number of operator coordinates rather
than the source exponent. The affine evaluation branch uses power one.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Module Transport
open scoped IsMulCommutative

variable {G H X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (π : RightAction G X) (xs : List X) (gs : List G)

def finish (out : Option (List G × G)) : Option (GeneratorCoset G) :=
  out.map fun z => ⟨NormalList.compute π xs gs z.1,z.2⟩

theorem finish_eq [CommGroup H] (f : G → H) (out : Option (List G × G)) :
    finish π xs gs out = close π xs (gs.map fun g => (g,f g)) out := by
  simp [finish,close,List.map_map,Function.comp_def]

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (a : Coordinates (ZMod p) V)
    (d : Coordinates (ZMod p) ρ.operators) (rs : List V)

def operatorBits (p t : ℕ) := p*t + 1

omit [DecidableEq G] in
theorem powerIndex_lt :
    ρ.powerIndex a d rs p < 2^operatorBits p d.tests.length := by
  unfold LinearRight.powerIndex
  apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p)).le _).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (echelon_length _ _)))

variable [Finite V] [ρ.Scalar] [DecidableEq ρ.operators]
    (hπ : Function.Injective π.toPerm)
include hπ

theorem pull_spec (y : ρ.operatorsˣ) {m w : ℕ} (hm : m < 2^w) :
    let t := prepare ρ.character m (Fintype.card X) gs y
    finish π xs gs (t.run service) = ρ.pullPower π xs gs y m ∧
    (t.requests service).length ≤ prepareUnits (Fintype.card X) gs.length w := by
  intro t
  constructor
  · rw [finish_eq π xs gs (fun g => ρ.character g ^ m)]
    exact prepare_exact ρ.character m π hπ gs y xs hm
  · exact (prepare_spec ρ.character m π hπ gs y hm).bound

theorem subspace_spec (y : ρ.operatorsˣ) :
    let m := ρ.powerIndex a d rs p
    let t := prepare ρ.character m (Fintype.card X) gs y
    finish π xs gs (t.run service) = ρ.pullPower π xs gs y m ∧
    (t.requests service).length ≤ prepareUnits (Fintype.card X) gs.length
      (operatorBits p d.tests.length) :=
  pull_spec π xs gs ρ hπ y (powerIndex_lt ρ a d rs)

theorem affine_spec (y : ρ.operatorsˣ) :
    let t := prepare ρ.character 1 (Fintype.card X) gs y
    finish π xs gs (t.run service) = ρ.pullPower π xs gs y 1 ∧
    (t.requests service).length ≤ prepareUnits (Fintype.card X) gs.length 1 :=
  pull_spec π xs gs ρ hπ y (by decide)

end GI.FiniteAlgebra.ScalarProgram
