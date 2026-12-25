module

public import GIReduce.Auxiliary.Residue.Implementation
public import GIReduce.Algebra.Finite.ModuleIso

@[expose] public section

/-!
# Prescriptions from three bases and a field presentation

The simultaneous decision computes both endomorphism bases. To
recover a witness at a particular group element use the module
isomorphism algorithm on just the given basis vectors. Witness
recovery works even for a nonsemisimple algebra.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {G : Type*} [Group G]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

namespace Rule

variable (P : Rule F G D (End F W) (End F X))
open Intertwiner

variable [DecidableEq F] {p k s w l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F) (w₁ : Basis (Fin w) F W)
  (w₂ : Basis (Fin l) F X)
variable {t : ℕ} (c : Basis (Fin t) F D) (g : G)

def witness := findIso d w₁ w₂ (fun i => P.left (c i))
  (fun i => P.right (P.action.act g (c i)))

omit [DecidableEq F] in
theorem on_basis (f : W →ₗ[F] X) :
    Valid (fun i => P.left (c i)) (fun i => P.right (P.action.act g (c i))) f ↔
      P.Implements g f := by
  refine ⟨fun ⟨hb,h⟩ => ⟨hb,?_⟩,fun h => ⟨h.1,fun i => h.2 (c i)⟩⟩
  intro y x
  let a : D →ₗ[F] X := f.comp ((LinearMap.applyₗ (R := F) (M₂ := W) x).comp P.left)
  let b : D →ₗ[F] X := (LinearMap.applyₗ (R := F) (M₂ := X) (f x)).comp
    (P.right.comp (P.action.act g))
  have he : a = b := c.ext fun i => h i x
  exact LinearMap.congr_fun he y

theorem witness_iff : (P.witness d w₁ w₂ c g).isSome ↔ P.spatial g := by
  rw [witness,findIso_iff,spatial]
  exact exists_congr (P.on_basis c g)

theorem witness_valid {f : W →ₗ[F] X} (hf : P.witness d w₁ w₂ c g = some f) :
    P.Implements g f := (P.on_basis c g f).mp (findIso_some _ _ _ _ _ hf)

def decideAll [Finite F] [IsSemisimpleRing P.subject] (hu : P.Unital) : Test P.spatial s := by
  let := Module.Finite.of_basis w₁
  let := Module.Finite.of_basis w₂
  have : Finite W := Module.finite_of_finite F
  have : Finite X := Module.finite_of_finite F
  have : Finite (End F W) := Module.finite_of_finite F
  exact P.testImplementation L d w₁ w₂ (w₁.end.reindex finProdFinEquiv)
    (w₂.end.reindex finProdFinEquiv) c hu

end Rule

end GI.Auxiliary.Residue
