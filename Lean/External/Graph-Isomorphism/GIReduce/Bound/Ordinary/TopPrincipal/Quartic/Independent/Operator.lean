module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Route

@[expose] public section

/-!
# An invertible simultaneous solution of the slot equations

We use the tensor coordinates only for existence. A slot equation in the
ambient representation uses the conjugate by its own original group
element, and is imposed only on the algebra of the indicated source.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

namespace Route

variable (w : Route π) (S : Decompose.System ρ π V)

private theorem aligned {j : I} (i : I) (g : G) (e : π g i = j)
    (a : End F (V j)) :
    S.f i (LinearEquiv.conjAlgEquiv F (retarget e (S.lift g i)) a) =
      ρ.onEnd.act g (S.f j a) := by
  subst j
  exact S.realizes g i a

theorem realizes (i : I) (a : End F (V (w.source i))) :
    S.f i (LinearEquiv.conjAlgEquiv F (w.lift S.motion rfl i) a) =
      ρ.onEnd.act (w.letter i) (S.f (w.source i) a) :=
  aligned S i (w.letter i) (w.place i) a

def Solves (T : End F U) : Prop :=
  ∀ i b, b ∈ (S.f (w.source i)).range →
    T * b = ρ.onEnd.act (w.letter i) b * T

variable [Fintype I] [DecidableEq I] [Module.Finite F U] [Nontrivial U]
    [∀ i, Module.Finite F (V i)]

def operator : U ≃ₗ[F] U :=
  (S.realization.choose.trans (w.tensor S.motion rfl)).trans S.realization.choose.symm

theorem implements (i : I) (b : End F U) (hb : b ∈ (S.f (w.source i)).range) :
    LinearEquiv.conjAlgEquiv F (w.operator S) b = ρ.onEnd.act (w.letter i) b := by
  obtain ⟨a,rfl⟩ := hb
  change LinearEquiv.conjAlgEquiv F (w.operator S) (S.f (w.source i) a) =
    ρ.onEnd.act (w.letter i) (S.f (w.source i) a)
  rw [← w.realizes S i a]
  apply (LinearEquiv.conjAlgEquiv F S.realization.choose).injective
  rw [S.realization.choose_spec.1,← w.slot_conj S.motion rfl i a,← S.realization.choose_spec.1]
  apply LinearMap.ext
  intro v
  let e := S.realization.choose
  let t := w.tensor S.motion rfl
  let b := S.f (w.source i) a
  change e (e.symm (t (e (b (e.symm (t.symm (e (e.symm v)))))))) =
    t (e (b (e.symm (t.symm v))))
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem solves : w.Solves S (w.operator S).toLinearMap := by
  intro i b hb
  rw [← w.implements S i b hb]
  apply LinearMap.ext
  intro v
  change (w.operator S) (b v) =
    (w.operator S) (b ((w.operator S).symm ((w.operator S) v)))
  rw [LinearEquiv.symm_apply_apply]

end Route

end GI.Vector.Coordinates.Independent

