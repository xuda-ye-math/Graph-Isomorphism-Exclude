module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.System
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Full
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Extend
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Transport
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Decomposition

@[expose] public section

/-!
# The tensor decomposition from a full family of matrix factors

The individual factors determine a representation of the endomorphism
algebra of their tensor product. Full generation makes this representation
a change of coordinates. Tensor transport then differs from the given
group action by one scalar.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module PiTensorProduct GI.FiniteAlgebra
open scoped TensorProduct

namespace System

variable {X G U F : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
variable [Fintype X] [DecidableEq X] [Module.Finite F U] [Nontrivial U]
    [∀ i, Module.Finite F (V i)] (S : System ρ π V)

theorem realization :
    ∃ e : U ≃ₗ[F] (⨂[F] i, V i),
      (∀ i a, LinearEquiv.conjAlgEquiv F e (S.f i a) = slot F V i a) ∧
      ∀ g, ∃ c : Fˣ, ∀ u, e (ρ.act g u) = (c : F) • S.motion.operator g (e u) := by
  obtain ⟨φ,hφ⟩ := extend S.f S.hc
  have hs : Function.Surjective φ := by
    have h : (⨆ i, (S.f i).range) ≤ φ.range := by
      apply iSup_le
      intro i
      rintro _ ⟨a,rfl⟩
      exact ⟨slot F V i a,hφ i a⟩
    rw [S.full] at h
    exact fun a => h (Algebra.mem_top : a ∈ (⊤ : Subalgebra F (End F U)))
  obtain ⟨e,he⟩ := full_inner φ hs
  refine ⟨e.symm,?_,?_⟩
  · intro i a
    rw [← hφ,he]
    exact (LinearEquiv.conjAlgEquiv F e).symm_apply_apply _
  · intro g
    have ht (A : End F (⨂[F] i, V i)) :
        LinearEquiv.conjAlgEquiv F (e.trans (ρ.equiv g)) A =
          LinearEquiv.conjAlgEquiv F ((S.motion.operator g).trans e) A := by
      have h := transport ρ S.motion φ S.f hφ S.realizes g A
      rw [he,he] at h
      exact h.symm
    obtain ⟨c,hc⟩ := scalar _ _ ht
    refine ⟨c,fun u => ?_⟩
    obtain ⟨t,rfl⟩ := e.surjective u
    have h : ρ.act g (e t) = (c : F) • e (S.motion.operator g t) := hc t
    rw [h,map_smul,e.symm_apply_apply,e.symm_apply_apply]

def decomposition : Decomposition ρ where
  X := X
  V := V
  e := S.realization.choose
  motion := S.motion
  acts := S.realization.choose_spec.2

theorem decomposition_slot (i : X) (a : End F (V i)) :
    LinearEquiv.conjAlgEquiv F S.decomposition.e (S.f i a) = slot F V i a :=
  S.realization.choose_spec.1 i a

include S in
theorem dimensions : finrank F U = ∏ i, finrank F (V i) := S.decomposition.dimensions

end System
end GI.Vector.Coordinates.Decompose
