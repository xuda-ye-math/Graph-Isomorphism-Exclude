module

public import GITheory.Auxiliary.Common.Forced

@[expose] public section

/-!
# Pulling a left ideal test back to the common algebra

Only the failure of right invariance is used. The argument applies
to the radical quotient and to any surjective algebra map.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M]

namespace Window

variable {W : Type*} [Ring W] [Algebra F W] {C : Subalgebra F M}
    (π : C →ₐ[F] W) (L N : Submodule F W)

def preimage : Submodule F M := (L.comap π.toLinearMap).map C.val.toLinearMap

theorem preimage_iff (a : C) : a.val ∈ preimage π L ↔ π a ∈ L := by
  constructor
  · rintro ⟨b,hb,he⟩
    have h : b = a := Subtype.ext he
    subst b
    exact hb
  · exact fun h => ⟨a,h,rfl⟩

theorem noninvariant (hs : Function.Surjective π) (h : ∃ x ∈ L, ∃ y : W, x*y ∉ L) :
    ¬ C ≤ preserving M (preimage π L) := by
  intro he
  obtain ⟨x,hx,y,hy⟩ := h
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  have hz := (preimage_iff π L (a*b)).mp
    ((he b.property) _ ((preimage_iff π L a).mpr hx))
  exact hy ((map_mul π a b) ▸ hz)

def residue (p : Cˣ) := Units.map π.toMonoidHom p

def ambient (p : Cˣ) := Units.map C.val.toMonoidHom p

theorem pull_move (p : Cˣ) (h : move L (residue π p) = N) :
    move (preimage π L) (ambient p) = preimage π N := by
  ext z
  rw [mem]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    apply (preimage_iff π N (a*p.val)).mpr
    rw [map_mul,← h,mem]
    exact ⟨π a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(a*(p⁻¹).val).val,(preimage_iff π L _).mpr ?_,?_⟩
    · change π a ∈ N at ha
      rw [← h,mem] at ha
      obtain ⟨b,hb,he⟩ := ha
      rw [map_mul,← he]
      change b*π p.val*π (p⁻¹).val ∈ L
      rwa [mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
    · change (a*(p⁻¹).val*p.val).val = a.val
      rw [mul_assoc,Units.inv_mul,mul_one]

end Window

end GI.Auxiliary.Common
