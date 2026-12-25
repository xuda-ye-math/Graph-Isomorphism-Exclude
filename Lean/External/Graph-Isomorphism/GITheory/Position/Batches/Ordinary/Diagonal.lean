module

public import GITheory.Position.Batches.Ordinary.Normalize
public import GITheory.Algebra.Finite.Units

@[expose] public section

/-!
# One endomorphism algebra per ordered constraint

Represent the i-th subspace by an endomorphism with that image. Act by
postcomposition with the common group lift and by independent invertible
precompositions. The correction algebra is the product of the full
endomorphism rings. Its dimension is the list length times n².
-/

noncomputable section

namespace GI.Position.Batches.Ordinary

open GI.FiniteAlgebra Module MulOpposite

abbrev Bundle (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (r : ℕ) :=
  Fin r → End F V

variable {F H V : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  (ρ : ProjectiveRight F H V) (r : ℕ) {n : ℕ}

def bundleBasis (b : Basis (Fin n) F V) : Basis (Fin (r*(n*n))) F (Bundle F V r) :=
  (Pi.basis (fun _ : Fin r => b.end.reindex finProdFinEquiv)).reindex
    ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)

def post (g : H) : Bundle F V r ≃ₗ[F] Bundle F V r :=
  LinearEquiv.piCongrRight fun _ : Fin r =>
    (LinearEquiv.refl F V).arrowCongr (lift ρ g)

theorem post_apply (g : H) (x : Bundle F V r) (i : Fin r) (v : V) :
    post ρ r g x i v = lift ρ g (x i v) := rfl

def diagonal : ProjectiveRight F H (Bundle F V r) where
  act := post ρ r
  act_mul g h := by
    obtain ⟨a,ha⟩ := (normalize ρ).act_mul g h
    refine ⟨a,fun x => ?_⟩
    funext i
    exact LinearMap.ext fun v => ha (x i v)

def context : Context F H (Bundle F V r) (Bundle F V r) where
  action := diagonal ρ r
  one x := funext fun i => LinearMap.ext fun v => lift_one ρ (x i v)
  commutes _ _ _ := rfl

theorem right_ideal_iff {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    (x y : A) :
    (∃ u : Aˣ, op u.val • x = y) ↔ (∃ a, x*a = y) ∧ (∃ b, y*b = x) := by
  rw [← cyclic_eq_iff_unit F,le_antisymm_iff,
    Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton,Submodule.mem_span_singleton,and_comm]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a.unop,ha⟩,⟨b.unop,hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨op a,ha⟩,⟨op b,hb⟩⟩

end GI.Position.Batches.Ordinary
