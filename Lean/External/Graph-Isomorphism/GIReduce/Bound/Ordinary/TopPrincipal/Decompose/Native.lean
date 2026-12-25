module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Chain
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Factor
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Native

@[expose] public section

/-!
# Native coordinate algebras of a complete chief series

The relative centralizer of every step is represented over the
commutant field. Inactive steps have a one-dimensional natural module.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates.Decompose
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem native_step (i : Fin C.n) :
    ∃ n : ℕ, ∃ f : End N.powerBase.K (Fin n → N.powerBase.K) →ₐ[N.powerBase.K]
        End N.powerBase.K N.V,
      Function.Injective f ∧
      f.range = C.native i.succ ⊓ Subalgebra.centralizer N.powerBase.K
        (C.native i.castSucc : Set (End N.powerBase.K N.V)) ∧
      C.native i.castSucc ⊔ f.range = C.native i.succ := by
  obtain ⟨_,⟨e⟩⟩ := C.native_matrix i.castSucc
  obtain ⟨_,⟨d⟩⟩ := C.native_matrix i.succ
  exact nested e d (C.native_mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)

def nativeDim (i : Fin C.n) : ℕ := (C.native_step i).choose

def nativeMap (i : Fin C.n) :
    End N.powerBase.K (Fin (C.nativeDim i) → N.powerBase.K) →ₐ[N.powerBase.K]
      End N.powerBase.K N.V :=
  (C.native_step i).choose_spec.choose

theorem native_injective (i : Fin C.n) : Function.Injective (C.nativeMap i) :=
  (C.native_step i).choose_spec.choose_spec.1

theorem native_range (i : Fin C.n) :
    (C.nativeMap i).range = C.native i.succ ⊓ Subalgebra.centralizer N.powerBase.K
      (C.native i.castSucc : Set (End N.powerBase.K N.V)) :=
  (C.native_step i).choose_spec.choose_spec.2.1

theorem native_join (i : Fin C.n) :
    C.native i.castSucc ⊔ (C.nativeMap i).range = C.native i.succ :=
  (C.native_step i).choose_spec.choose_spec.2.2

theorem native_nonzero (i : Fin C.n) : C.nativeDim i ≠ 0 := by
  have := C.nontrivial
  intro h
  have he : (1 : End N.powerBase.K (Fin (C.nativeDim i) → N.powerBase.K)) = 0 := by
    apply LinearMap.ext
    intro v
    funext j
    have := j.isLt
    omega
  have hx := congrArg (C.nativeMap i) he
  rw [map_one,map_zero] at hx
  exact one_ne_zero hx

theorem native_normal (i : Fin C.n) (g : N.G) :
    (C.nativeMap i).range.map
      (LinearEquiv.conjAlgEquiv N.powerBase.K (N.powerBase.representation.equiv g)).toAlgHom =
      (C.nativeMap i).range := by
  let e := LinearEquiv.conjAlgEquiv N.powerBase.K (N.powerBase.representation.equiv g)
  rw [C.native_range,Algebra.map_inf _ e.injective,C.native_normalizes,
    centralizer_normalized _ _ (C.native_normalizes i.castSucc g)]

theorem native_factor (i : Fin C.n) (b : (C.native i.succ)ˣ)
    (hb : ∀ x ∈ C.native i.castSucc, b.val.val * x * b.inv.val ∈ C.native i.castSucc) :
    ∃ a : (C.native i.castSucc)ˣ,
      ∃ L : (Fin (C.nativeDim i) → N.powerBase.K) ≃ₗ[N.powerBase.K] (Fin (C.nativeDim i) → N.powerBase.K),
        b.val.val = a.val.val * C.nativeMap i L.toLinearMap := by
  obtain ⟨_,⟨e⟩⟩ := C.native_matrix i.castSucc
  exact GI.Vector.Coordinates.Decompose.factor e (C.native_mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)
    (C.nativeMap i) (C.native_injective i) (C.native_range i) b hb

end GI.Vector.Affine.Frame.Chief
