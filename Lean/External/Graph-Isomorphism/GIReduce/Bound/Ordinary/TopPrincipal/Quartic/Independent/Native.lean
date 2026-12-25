module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Unique
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Change

@[expose] public section

/-!
# The native implementer in the coordinates of the scalar extension

The displayed principal chart uses the scalar extension to the same
field. Its tensor coordinates need not have been chosen compatibly with
the native ones. Pulling back its operator gives a solution of the native
equations, and uniqueness removes any dependence on these choices.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

namespace Route

variable (w : Route π)

variable {n : I → ℕ} (S : Decompose.System ρ π (fun i => Fin (n i) → F))
    [Fintype I] [DecidableEq I] [Module.Finite F U] [Nontrivial U]

def native : U ≃ₗ[F] U :=
  (((TensorProduct.lid F U).symm).trans (w.operator (S.change F))).trans
    (TensorProduct.lid F U)

theorem native_apply (x : U) : (TensorProduct.lid F U).symm (w.native S x) =
    w.operator (S.change F) ((TensorProduct.lid F U).symm x) := by
  simp only [native,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem native_nonzero : (w.native S).toLinearMap ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : U)
  exact hx ((w.native S).injective ((LinearMap.congr_fun h x).trans (map_zero _).symm))

theorem native_solves : w.Solves S (w.native S).toLinearMap := by
  intro i b hb
  obtain ⟨A,rfl⟩ := hb
  let T := S.f (w.source i) A
  let L := (S.change F).f (w.source i) A
  let e := (TensorProduct.lid F U).symm
  have ht (x : U) : e (T x) = L (e x) :=
    Decompose.Diagonal.native_action (S.f (w.source i)) A x
  have he (g : G) (x : U) :
      (ρ.act g).baseChange F (e x) = e (ρ.act g x) := by
    simp only [e,TensorProduct.lid_symm_apply,LinearMap.baseChange_tmul]
  have hz := w.solves (S.change F) i L ⟨A,rfl⟩
  apply LinearMap.ext
  intro x
  apply e.injective
  change e (w.native S (T x)) =
    e (ρ.act (w.letter i) (T (ρ.act (w.letter i)⁻¹ (w.native S x))))
  rw [← he,ht,← he,w.native_apply,w.native_apply,ht]
  exact LinearMap.congr_fun hz (e x)

theorem native_proportional (T : End F U) (hn : T ≠ 0) (ht : w.Solves S T) :
    ∃ c : Fˣ, ∀ x, T x = (c : F) • w.native S x := by
  obtain ⟨a,ha⟩ := w.proportional S T hn ht
  obtain ⟨b,hb⟩ := w.proportional S _ (w.native_nonzero S) (w.native_solves S)
  refine ⟨a*b⁻¹,fun x => ?_⟩
  have h : w.native S x = (b : F) • w.operator S x := hb x
  rw [ha,h,← mul_smul,← Units.val_mul,inv_mul_cancel_right]

end Route

end GI.Vector.Coordinates.Independent

