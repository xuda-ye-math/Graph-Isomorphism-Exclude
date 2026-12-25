module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Contract

@[expose] public section

/-!
# Projecting in the local fourth-power bases

The operation receives a rectangular matrix for each local quotient.
Its tensor product is evaluated entry by entry. The same pivot supplies
one common nonzero factor for all comparisons.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F X R : Type} {I K : X → Type}

def assemble (p : ∀ i, K i → Four (I i) → F)
    (r : ∀ i, K i) (j : Four (∀ i, I i)) (i : X) : F :=
  p i (r i) ((j.1.1 i,j.1.2 i),(j.2.1 i,j.2.2 i))

variable [Field F] {V W : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (b : ∀ i, Basis (I i) F (V i)) (c : ∀ i, Basis (K i) F (W i))
    (q : ∀ i, FourthPower.Space F (V i) →ₗ[F] W i)
    (p : ∀ i, K i → Four (I i) → F)

def MatrixRows : Prop := ∀ i r j, p i r j = (c i).repr (q i (fourBasis (b i) j)) r

variable [Fintype X]

noncomputable def quotientMap :
    FourthPower.Space F (⨂[F] i, V i) →ₗ[F] (⨂[F] i, W i) :=
  (PiTensorProduct.map q).comp (grouped F V).toLinearMap

theorem assembled (hp : MatrixRows b c q p) (r : ∀ i, K i) (j : Four (∀ i, I i)) :
    ∏ i, assemble p r j i = (Basis.piTensorProduct c).repr
      (quotientMap q (fourBasis (Basis.piTensorProduct b) j)) r := by
  unfold MatrixRows at hp
  rcases j with ⟨⟨s,t⟩,⟨u,v⟩⟩
  simp only [assemble,hp,quotientMap,fourBasis,Basis.tensorProduct_apply,
    Basis.piTensorProduct_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,grouped,
    LinearEquiv.trans_apply,TensorProduct.congr_tmul,interchange_pure,PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]

theorem load_injective {T : Type} {l : List T} (h : Listing l) :
    Function.Injective (load (F := F) l) := by
  classical
  intro u v he
  funext i
  rw [← lookup_load l u i (h.full i),he,lookup_load l v i (h.full i)]

namespace Input

variable [DecidableEq F] [DecidableEq R] {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X} (D : Input F X R I)
    (S : System ρ π V) (a : Basis R F U)
    [Fintype R] [DecidableEq X] [∀ i, DecidableEq (I i)] [Fintype (∀ i, I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (h : D.Valid S a b) (z : Pivot R F) (hz : D.Found z)
    (hp : MatrixRows b c q p) (rows : List (∀ i, K i))

include h hz hp in
theorem project_run (x : U) :
    (D.project z rows (assemble p) (a.repr x)).run arithmetic =
      load rows ((Basis.piTensorProduct c).repr ((D.factor S a b z)⁻¹ ^ 4 •
        quotientMap q (fourth F (Units.tensorIso S) (FourthPower.tensor F x)))) := by
  rw [project,Query.run_bind,D.power_run z S a b h hz,Query.visit_run]
  apply List.map_congr_left
  intro r _
  rw [Query.run_bind,Query.run]
  congr 1
  let φ := ((Basis.piTensorProduct c).coord r).comp (quotientMap q)
  rw [contract_linear h.slots h.columns.prod.prod (fourBasis (Basis.piTensorProduct b)) φ
    (assemble p r) (assembled b c q p hp r) (FourthPower.tensor F ((D.factor S a b z)⁻¹ • Units.tensorIso S x))]
  simp only [φ,LinearMap.comp_apply,Basis.coord_apply,FourthPower.tensor_smul,map_smul]
  simp only [fourth,FourthPower.tensor,TensorProduct.congr_tmul,Finsupp.smul_apply]

include h hz hp in
theorem project_eq (hr : Listing rows) (x y : U) :
    (D.project z rows (assemble p) (a.repr x)).run arithmetic =
      (D.project z rows (assemble p) (a.repr y)).run arithmetic ↔
    quotientMap q (fourth F (Units.tensorIso S) (FourthPower.tensor F x)) =
      quotientMap q (fourth F (Units.tensorIso S) (FourthPower.tensor F y)) := by
  rw [project_run b c q p D S a h z hz hp,project_run b c q p D S a h z hz hp,
    (load_injective hr).eq_iff]
  constructor
  · intro he
    have he' := (Basis.piTensorProduct c).repr.injective (Finsupp.ext fun i => congrFun he i)
    exact smul_right_injective _ (pow_ne_zero 4 (inv_ne_zero (D.factor_ne S a b h z hz))) he'
  · intro he
    rw [he]

end Input
end GI.Vector.Coordinates.Decompose.Effective
