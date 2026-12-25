module

public import GITheory.LogSquared.Models.PolarSplit

@[expose] public section

/-!
# Normalize an anisotropic binary tail by its first diagonal entry
-/

namespace GI.LogSquared.Models
open Matrix Module GI.Simple.ClassicalBridge _root_.CFSG.Open
open scoped MatrixGroups
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {Q : QuadraticForm F V}
open GI.ClassicalGroup
variable {Z : Type} [AddCommGroup Z] [Module F Z] [Finite Z] {n : ℕ}


omit [Finite Z] [Finite F] in
theorem binary_value (R : QuadraticForm F Z) (u : (Fin 2 → F) ≃ₗ[F] Z)
    (anis : ∀ z : Z, R z = 0 → z = 0) :
    ∃ a b c : F, a ≠ 0 ∧ (∀ s : F, s^2 + b*s + c ≠ 0) ∧
      ∀ x, R (u x) = a * (x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) := by
  let v : Fin 2 → F := ![1,0]
  let w : Fin 2 → F := ![0,1]
  let a := R (u v)
  have ha : a ≠ 0 := by
    intro hz
    have hv := u.injective ((anis _ hz).trans (map_zero u).symm)
    simpa [v] using congrFun hv 0
  let b := QuadraticMap.polar R (u v) (u w) / a
  let c := R (u w) / a
  have he (x : Fin 2 → F) : R (u x) = a * (x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) := by
    have hx : x = x 0 • v + x 1 • w := by
      funext i
      fin_cases i <;> simp [v,w]
    calc
      _ = R (u (x 0 • v + x 1 • w)) := congrArg (fun z => R (u z)) hx
      _ = _ := by
        rw [map_add,map_smul,map_smul,QuadraticMap.map_add R,
          QuadraticMap.map_smul,QuadraticMap.map_smul,QuadraticMap.polar_smul_left,
          QuadraticMap.polar_smul_right]
        simp only [smul_eq_mul,b,c]
        change x 0 * x 0 * a + _ + _ = _
        field_simp
        ring
  refine ⟨a,b,c,ha,?_,he⟩
  intro s hs
  let x : Fin 2 → F := ![s,1]
  have hz : R (u x) = 0 := by rw [he]; simp [x,hs]
  have hx := u.injective ((anis _ hz).trans (map_zero u).symm)
  exact one_ne_zero (show (1 : F) = 0 from congrFun hx 1)

end GI.LogSquared.Models
