module

public import GITheory.Auxiliary.SingleExponential.Projection.Coefficients
public import GITheory.Auxiliary.Common.Support
public import GITheory.Auxiliary.Residue.Products

@[expose] public section

/-!
# Removing the projective lift from a label

Two matrices over the same label differ by a scalar. The original
coefficient units absorb that scalar even after restricting to a
common algebra, since the resulting physical matrix is unchanged.
Thus a set-theoretic choice of lift is enough for multiplication of
the new family modulo its correction algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Model.Lifts

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection GI.Auxiliary.Common
open Module MulOpposite

variable {F V M G : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] [Group G] {ρ : ProjectiveRight F G V} (L : Lifts ρ)
    (A : Type*) [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Module.Finite F A]
    (hc : ∀ g x (a : A), ρ.act g (op a • x) = op a • ρ.act g x)

theorem same {g h : L.group} (e : L.label g = L.label h)
    (R : Regular F V M) (p : Mˣ) :
    R.Label (L.side A hc) g p ↔ R.Label (L.side A hc) h p := by
  have move (s t : L.group) (he : L.label s = L.label t)
      (hs : R.Label (L.side A hc) s p) : R.Label (L.side A hc) t p := by
    obtain ⟨u,hu⟩ := hs
    obtain ⟨a,ha⟩ := L.backward A hc s u
    obtain ⟨v,hv⟩ := L.forward A hc t a
    exact ⟨v,(hv _).trans (by rw [← he,← ha]; exact hu)⟩
  exact ⟨move g h e,move h g e.symm⟩

end GI.Auxiliary.SingleExponential.Model.Lifts

namespace GI.Auxiliary.Residue.Family

variable {F M G K H : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group K] [Group H]
    (E : Family F G M) (label : G →* H) (π : K →* H) (s : K → G)
    (project : ∀ a, label (s a) = π a)
    (constant : ∀ g h, label g = label h → ∀ u, E.allows g u ↔ E.allows h u)

def along : Family F K M where
  coeff := E.coeff
  lift a := E.lift (s a)
  normal a := E.normal _
  one := by
    have h := (constant (s 1) 1 (by rw [project,map_one,map_one]) _).mp (E.base (s 1))
    have product := E.coeff.mul_mem h E.one
    rwa [← Units.val_mul,inv_mul_cancel_right] at product
  factor a b := (constant (s a*s b) (s (a*b)) (by rw [map_mul,project,project,project,map_mul])
    _).mp (E.times (E.base _) (E.base _))

theorem along_iff (a : K) (g : G) (h : label g = π a) (u : Mˣ) :
    (E.along label π s project constant).allows a u ↔ E.allows g u :=
  constant (s a) g ((project a).trans h.symm) u

end GI.Auxiliary.Residue.Family
