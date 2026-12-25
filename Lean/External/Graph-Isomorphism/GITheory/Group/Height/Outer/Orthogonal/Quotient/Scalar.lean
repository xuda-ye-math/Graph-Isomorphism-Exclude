module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Semilinear
public import GITheory.Group.Height.Outer.PSp.Field.Swap

@[expose] public section

/-!
# Linear representatives for commutators

The two products of two semilinear similarities have the same field
automorphism, with multipliers differing by a square. Consequently
their quotient acts by a scalar times an ordinary isometry.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

open scoped commutatorElement

theorem coord_commutator (a b : pair hr q) (x : Z) :
    coord hr q hk ⁅a,b⁆ (coord hr q hk b (coord hr q hk a x)) =
      coord hr q hk a (coord hr q hk b x) := by
  rw [← coord_mul,← coord_mul,← coord_mul,commutatorElement_def,mul_assoc (a*b) a⁻¹ b⁻¹,
    ← mul_inv_rev,mul_assoc (_ * (b*a)⁻¹) b a,inv_mul_cancel_right]

include hq in
theorem commutator_isometric (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (a b : pair hr q) :
    ∃ (d : F) (g : Z ≃ₗ[F] Z), g ∈ group R ∧ ∀ x, coord hr q hk ⁅a,b⁆ x = d • g x := by
  obtain ⟨σ,m,hm,hσ,hA⟩ := semilinear hr q hq hk hsize a
  obtain ⟨τ,n,hn,hτ,hB⟩ := semilinear hr q hq hk hsize b
  obtain ⟨r,hr',he⟩ := Symp.swap_square hm hn σ τ
  let C := coord hr q hk ⁅a,b⁆
  have hC (t : F) (y : Z) : C (t • y) = t • C y := by
    obtain ⟨c,rfl⟩ := (τ * σ).surjective t
    obtain ⟨u,rfl⟩ := (coord hr q hk b).surjective y
    obtain ⟨x,rfl⟩ := (coord hr q hk a).surjective u
    unfold C
    rw [RingAut.mul_apply,← hτ,← hσ,coord_commutator,coord_commutator,hτ,hσ,
      ← RingAut.mul_apply σ τ,RankTwo.field_commute σ τ,RingAut.mul_apply]
  let e := C.toEquiv.trans (LinearEquiv.smulOfNeZero F Z r hr').toEquiv
  have he' (x : Z) : e x = r • C x := rfl
  have hl : IsLinearMap F (e : Z → Z) := by
    constructor
    · intro x y
      rw [he',he',he',map_add,smul_add]
    intro t x
    rw [he',he',hC,smul_comm]
  refine ⟨r⁻¹,e.toLinearEquiv hl,(mem_group _ _).mpr ?_,fun x => ?_⟩
  · intro y
    obtain ⟨u,rfl⟩ := (coord hr q hk b).surjective y
    obtain ⟨x,rfl⟩ := (coord hr q hk a).surjective u
    change R (r • coord hr q hk ⁅a,b⁆ _) = _
    rw [coord_commutator,QuadraticMap.map_smul,smul_eq_mul,hA,hB,hB,hA,map_mul,map_mul,
      ← RingAut.mul_apply σ τ,RankTwo.field_commute σ τ,RingAut.mul_apply]
    calc
      _ = r^2 * (m * σ n) * τ (σ (R x)) := by ring
      _ = _ := by rw [he,mul_assoc]
  change C x = r⁻¹ • (r • C x)
  rw [inv_smul_smul₀ hr']

end GI.Height.OuterBudget.Quad
