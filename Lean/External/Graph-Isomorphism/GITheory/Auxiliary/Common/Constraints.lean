module

public import GITheory.Auxiliary.Common.Full

@[expose] public section

/-!
# Independent constraints on the two common units

A history is imposed on each unit separately. For the second side
the left coset in the common algebra is a right coset in the opposite
algebra. Its permutation label is unchanged.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

def constrained (P Q : Mˣ → Prop) (u : Mˣ) : Set (G × H) :=
  {g | ∃ p q, R.Label A g.1 p ∧ R.flip.Label B g.2 (turn q) ∧
    P p ∧ Q q ∧ q*p = u}

def atPair (C D : Subalgebra F M) := R.constrained A B (fun p => p.val ∈ C) (fun q => q.val ∈ D)

def within (C : Subalgebra F M) := R.atPair A B C C

def impose (C D : Subalgebra F M) (d t : Mˣ) :=
  R.constrained A B (fun p => (p*d⁻¹).val ∈ C) (fun q => (t⁻¹*q).val ∈ D)

theorem beginAt (u : Mˣ) : R.within A B ⊤ u = R.equation A B u := by
  ext z
  simp only [within,atPair,constrained,equation,Set.mem_ofPred_eq,Algebra.mem_top,true_and]

variable {R A B} {C D : Subalgebra F M} {d t u : Mˣ}

theorem left_image : Prod.fst '' R.impose A B C D d t u ⊆ R.history C d A := by
  rintro _ ⟨⟨g,h⟩,⟨p,q,hp,_,hc,_,_⟩,rfl⟩
  exact (R.history_iff _ _ _ _).mpr ⟨p,hp,hc⟩

theorem right_image :
    Prod.snd '' R.impose A B C D d t u ⊆ R.flip.history D.op (turn t) B := by
  rintro _ ⟨⟨g,h⟩,⟨p,q,_,hq,_,hd,_⟩,rfl⟩
  exact (R.flip.history_iff _ _ _ _).mpr ⟨_,hq,hd⟩

theorem imposed_in [Finite M] {L : Subalgebra F M} (hc : C ≤ L) (hd : D ≤ L)
    (hl : d.val ∈ L) (hr : t.val ∈ L) : R.impose A B C D d t u ⊆ R.within A B L u := by
  rintro z ⟨p,q,hp,hq,hc',hd',he⟩
  refine ⟨p,q,hp,hq,?_,?_,he⟩
  · simpa only [← Units.val_mul,inv_mul_cancel_right] using L.mul_mem (hc hc') hl
  · simpa only [← Units.val_mul,mul_inv_cancel_left] using L.mul_mem hr (hd hd')

end Regular

end GI.Auxiliary.Common
