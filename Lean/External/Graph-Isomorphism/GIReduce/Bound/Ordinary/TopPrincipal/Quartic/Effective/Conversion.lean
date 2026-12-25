module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Pivot

@[expose] public section

/-!
# Both directions of the tensor coordinate conversion

The two lists are computed in the specified row and column orders.
The field scalar from the pivot occurs inversely in the forward map
and directly in the backward map.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Input

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {F X R : Type} [Field F] [DecidableEq F] [DecidableEq R] {I : X → Type}
    {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (D : Input F X R I) (S : System ρ π V) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))
    [Fintype R] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (h : D.Valid S a b) (z : Pivot R F)

noncomputable def factor : F :=
  (Basis.piTensorProduct b).repr (Units.tensorIso S (a z.col)) D.anchor

include h in
theorem factor_ne (hz : D.Found z) : D.factor S a b z ≠ 0 :=
  (D.factors S a b h z hz).2.1

include h in
theorem coefficient_run (hz : D.Found z) (x : U) (j : ∀ i, I i) :
    (D.coefficient z (a.repr x) j).run arithmetic =
      (Basis.piTensorProduct b).repr ((D.factor S a b z)⁻¹ • Units.tensorIso S x) j := by
  obtain ⟨he,_,hr⟩ := D.factors S a b h z hz
  rw [coefficient,Query.run_bind,Query.run,arithmetic,D.evaluate S a b h,he,
    mul_div_mul_right _ _ hr,div_eq_mul_inv,mul_comm,map_smul,Finsupp.smul_apply]
  rfl

include h in
theorem read_run (hz : D.Found z) (x : U) :
    (D.read z (a.repr x)).run arithmetic = load D.columns
      ((Basis.piTensorProduct b).repr ((D.factor S a b z)⁻¹ • Units.tensorIso S x)) := by
  rw [read,Query.visit_run]
  apply List.map_congr_left
  intro j _
  rw [Query.run_bind,Query.run,D.coefficient_run S a b h z hz]

variable [Fintype (∀ i, I i)]

include h in
theorem component_run (v : ⨂[F] i, V i) (r : R) :
    (D.component z ((Basis.piTensorProduct b).repr v) r).run arithmetic =
      a.repr ((Units.tensorIso S).symm (D.factor S a b z • v)) r := by
  let B := Basis.piTensorProduct b
  let e := Units.tensorIso S
  let c := D.factor S a b z
  have hv : e.symm (c • v) = ∑ j, B.repr v j • (c • e.symm (B j)) := by
    rw [map_smul]
    have he : e.symm v = ∑ j, B.repr v j • e.symm (B j) := by
      simpa only [map_sum,map_smul] using congrArg e.symm (B.sum_repr v).symm
    rw [he,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [component,Query.run_bind,Query.visit_run]
  simp only [Query.run_bind,Query.run,spike_eq a,D.evaluate S a b h]
  change (dot (B.repr v) (load D.columns (fun j => c * a.repr (e.symm (B j)) r))).run
    arithmetic = a.coord r (e.symm (c • v))
  rw [dot_load h.columns,hv,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Basis.coord_apply]

include h in
theorem write_run (v : ⨂[F] i, V i) :
    (D.write z ((Basis.piTensorProduct b).repr v)).run arithmetic =
      load D.rows (a.repr ((Units.tensorIso S).symm (D.factor S a b z • v))) := by
  rw [write,Query.visit_run]
  apply List.map_congr_left
  intro j _
  rw [Query.run_bind,Query.run,D.component_run S a b h z]

include h in
theorem round_trip (hz : D.Found z) (x : U) :
    let v := (D.read z (a.repr x)).run arithmetic
    (D.write z (fun j => lookup j v)).run arithmetic = load D.rows (a.repr x) := by
  rw [D.read_run S a b h z hz]
  have he (w : (∀ i, I i) → F) : (fun j => lookup j (load D.columns w)) = w :=
    funext fun j => lookup_load _ _ _ (h.columns.full j)
  dsimp only
  rw [he,D.write_run S a b h z,smul_inv_smul₀ (D.factor_ne S a b h z hz),
    LinearEquiv.symm_apply_apply]

end GI.Vector.Coordinates.Decompose.Effective.Input
