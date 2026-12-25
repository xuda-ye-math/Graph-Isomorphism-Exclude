module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Transport
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split.Obstruction

@[expose] public section

/-!
# Elimination of the split four-dimensional case

If the two-dimensional complementary form has a nonzero isotropic
vector, it is a hyperbolic plane. The determinant of a two by two
matrix gives coordinates for the sum of the two planes. In these
coordinates the two commuting factors rule out the proposed quotient.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal Matrix

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]

namespace Split

def pairs (F : Type*) [Field F] : M F ≃ₗ[F] (F × F) × (F × F) where
  toFun x := ((x 0 0,x 1 1),(x 0 1,-x 1 0))
  map_add' x y := by simp [Prod.mk_add_mk,add_comm]
  map_smul' a x := by simp
  invFun x := !![x.1.1,x.2.1;-x.2.2,x.1.2]
  left_inv x := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv x := by simp

theorem matrix_model [Finite Z] {R : QuadraticForm F Z} (P : Plane R)
    (hn : Module.finrank F Z = 2) :
    ∃ e : M F ≃ₗ[F] Model F Z, ∀ x, form R (e x) = x.det := by
  have hr := P.dimension
  let _ := Module.Finite.of_finite (R := F) (M := P.rest)
  have : Subsingleton P.rest := Module.finrank_zero_iff.mp (by omega : Module.finrank F P.rest = 0)
  let _ : Unique P.rest := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  let a : (F × F) ≃ₗ[F] Z := LinearEquiv.prodUnique.symm.trans P.coords
  refine ⟨(pairs F).trans ((LinearEquiv.refl F (F × F)).prodCongr a),fun x => ?_⟩
  change x 0 0 * x 1 1 + R (P.coords ((x 0 1,-x 1 0),0)) = x.det
  rw [P.value,det_fin_two]
  simp [sub_eq_add_neg]

end Split

theorem no_split [Finite F] [Finite Z] [IsSimpleGroup T] [Group.IsPerfect T]
    (R : QuadraticForm F Z) (hd : R.polarBilin.Nondegenerate) (hf : 3 ≤ Nat.card F)
    (q : Omega R →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (Omega R))
    (hn : Module.finrank F Z = 2) : ∀ v, R v = 0 → v = 0 := by
  intro v hv
  by_contra h
  have hr : R.radical = ⊥ := by
    apply bot_unique
    intro x hx
    exact hd.1 x (fun y => LinearMap.congr_fun hx.2 y)
  obtain ⟨P⟩ := plane_of_isotropic hr h hv
  obtain ⟨e,he⟩ := Split.matrix_model P hn
  let a : Split.derived F ≃* Omega R := derivedEquiv e he
  apply Split.obstruction hf (q.comp a.toMonoidHom) (hq.comp a.surjective)
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply a.injective
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hk (show a x ∈ q.ker from hx)) _

end GI.Height.OuterBudget.Quad
