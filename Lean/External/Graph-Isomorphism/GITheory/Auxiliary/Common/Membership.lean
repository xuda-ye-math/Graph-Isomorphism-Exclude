module

public import GITheory.Auxiliary.Common.Preimage

@[expose] public section

/-!
# Membership in a right coset of the history units

The original coefficient correction is unchanged. The other correction
comes from the physical preimage. This equivalence retains the actual
first unit, which is needed when the origin changes.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable (C : Subalgebra F M) (d : Mˣ) (z : V)

def Fits := ∃ p : Mˣ, z = R.read p.val ∧ (p*d⁻¹).val ∈ C

def recover (t : (R.pull C)ˣ) : Mˣ := R.translate C t⁻¹ * d

theorem recover_mem (t : (R.pull C)ˣ) : (R.recover C d t*d⁻¹).val ∈ C := by
  rw [recover,mul_inv_cancel_right]
  exact R.translate_mem C _

theorem recover_eq {t : (R.pull C)ˣ} (ht : push z (extend t) = R.read d.val) :
    z = R.read (R.recover C d t).val := by
  change z = R.read ((R.translate C t⁻¹).val*d.val)
  rw [← R.translate_act,← ht,show extend t⁻¹ = (extend t)⁻¹ from map_inv _ _,push_inv]

variable [Module.Finite F R.E] [Finite (RowEnd F V)] [Finite M]

theorem fits_iff :
    R.Fits C d z ↔ ∃ t : (R.pull C)ˣ, push z (extend t) = R.read d.val := by
  constructor
  · rintro ⟨p,rfl,hp⟩
    obtain ⟨t,ht⟩ := R.translate_onto C _ (inverse_mem C (t := p*d⁻¹) hp)
    refine ⟨t,?_⟩
    rw [R.translate_act,ht,← Units.val_mul,mul_inv_rev,inv_inv,inv_mul_cancel_right]
  · rintro ⟨t,ht⟩
    exact ⟨_,R.recover_eq C d z ht,R.recover_mem C d t⟩

variable {G : Type*} [Group G] (A : Side F G V)

def history : Set G :=
  {g | ∃ u : A.coeffˣ, R.Fits C d (push R.x (A.matrix (g,u)))}

theorem projected : R.history C d A = A.question (R.pull C) R.x (R.read d.val) := by
  ext g
  simp only [history,Side.question,Set.mem_ofPred_eq,R.fits_iff]

theorem history_closed (h : Cross A.operators R.E) : TernaryClosed (R.history C d A) := by
  rw [R.projected]
  exact Side.closed (h.mono (Set.Subset.refl _) (R.pull_le C)) _ _

end Regular

end GI.Auxiliary.Common
