module

public import GITheory.Auxiliary.Common.Window

@[expose] public section

/-!
# One necessary subspace equality cuts both histories

An exact solution carrying the first subspace to the second lies
in the selected coset on the first side. Its second coordinate lies
in a left coset of the same algebra. The two tests can be run
independently, with one common target after normalization.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable (C : Subalgebra F M) (u : Mˣ) (L N : Submodule F M)

def Forces : Prop :=
  ∀ g h p q, R.Label A g p → R.flip.Label B h (turn q) →
    p.val ∈ C → q.val ∈ C → q*p = u → Window.move L p = N

variable {R A B C u L N} (hf : R.Forces A B C u L N)

include hf in
theorem Forces.reject (missing : ¬ ∃ p : Mˣ, p.val ∈ C ∧ Window.move L p = N) :
    R.within A B C u = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨p,q,hp,hq,hm,hn,he⟩
  exact missing ⟨_,hm,hf _ _ _ _ hp hq hm hn he⟩

variable [Finite M] {d a b : Mˣ}

include hf in
theorem Forces.both (hu : u.val ∈ C) (hd : d.val ∈ C) (hm : Window.move L d = N) :
    let I := Window.stabilizer C L
    R.within A B C u = R.impose A B I I d (u*d⁻¹) u := by
  intro I
  refine Set.Subset.antisymm ?_ (imposed_in (Window.le _ _) (Window.le _ _)
    hd (C.mul_mem hu (inverse_mem C hd)))
  rintro z ⟨p,q,hp,hq,h₁,h₂,he⟩
  have hk := (Window.translate C L N h₁ hd hm).mp (hf _ _ _ _ hp hq h₁ h₂ he)
  refine ⟨p,q,hp,hq,hk,?_,he⟩
  change ((u*d⁻¹)⁻¹*q).val ∈ I
  have ht := inverse_mem I (t := p*d⁻¹) hk
  rw [mul_inv_rev,inv_inv] at ht
  rwa [mul_inv_rev,inv_inv,← he,mul_inv_rev,mul_assoc d,inv_mul_cancel_right]

theorem new_target {I : Subalgebra F M} (ha : (a*d⁻¹).val ∈ I)
    (hb : ((u*d⁻¹)⁻¹*b).val ∈ I) : (b⁻¹*u*a⁻¹).val ∈ I := by
  have h := I.mul_mem (inverse_mem I hb) (inverse_mem I ha)
  rwa [← Units.val_mul,mul_inv_rev,inv_inv,mul_inv_rev (a : Mˣ),inv_inv,← mul_assoc,
    ← mul_assoc,inv_mul_cancel_right] at h

end Regular

end GI.Auxiliary.Common
