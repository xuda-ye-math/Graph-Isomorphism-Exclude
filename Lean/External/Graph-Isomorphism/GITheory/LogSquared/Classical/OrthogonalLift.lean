module

public import GITheory.LogSquared.Classical.PolarTriple

@[expose] public section

/-!
# Additive lifts for the derived orthogonal group without splitting assumptions
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

open GI.FiniteAlgebra Natural

theorem Frame.inj (A : Frame Q R) (hr : R.polarBilin.Nondegenerate) :
    Function.Injective A.i := by
  apply (injective_iff_map_eq_zero A.i).mpr
  intro v hv
  apply hr.1 v
  intro w
  change polar R v w = 0
  have h : polar R v w = polar Q (A.i v) (A.i w) := by simp only [polar,← map_add,A.value]
  rw [h,hv,polar_zero_left]

theorem Frame.faithful [Finite F] [Finite W] (A : Frame Q R)
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
    (hr : R.polarBilin.Nondegenerate) : Function.Injective (A.Y hq hd) := by
  intro v w he
  have ht (v : V) : (A.Y hq hd v).val A.y.v = A.y.v + A.i v + (-R v) • A.y.u := by
    rw [← A.value]
    exact slide_partner A.y hq hd ⟨_,A.py v⟩
  have hm := ht v
  rw [he,ht w] at hm
  let b (v : V) : (F × F) × A.y.rest := ((-R v,1),⟨A.i v,A.py v⟩)
  have hb (v : V) : A.y.join (b v) = A.y.v + A.i v + (-R v) • A.y.u := by
    change (-R v) • A.y.u + (1 : F) • A.y.v + A.i v = _
    rw [one_smul,add_assoc,add_comm]
  rw [← hb,← hb] at hm
  exact A.inj hr (congrArg (fun t => t.2.val) (A.y.injective hm.symm))

variable {K J M : Type*} [Field K] [Group J] [AddCommGroup M] [Module K M]

theorem orthogonal_lift [Finite F] [Finite W] (hq : Q.polarBilin.Nondegenerate)
    (hd : 13 ≤ Module.finrank F W) (ρ : ProjectiveRight K J M) (π : omegaGroup Q →* J) :
    ∃ (P : Plane Q) (S : Plane P.tail) (T : Plane S.tail)
        (L : Multiplicative (↥T.rest) →* (M ≃ₗ[K] M)),
      let A := triple P S T
      let Y := A.Y hq (by omega)
      T.tail.polarBilin.Nondegenerate ∧ Module.finrank F W = 6 + Module.finrank F T.rest ∧
      Function.Injective Y ∧ (∀ v w, Y (v+w) = Y v * Y w) ∧
      (∀ v, Align ρ π (Y v) (L (ofAdd v))) ∧
      ∀ (h : omegaGroup T.tail) (a : M ≃ₗ[K] M), Align ρ π (A.H h) a →
        ∀ v, MulAut.conj a (L (ofAdd v)) = L (ofAdd (h.val v)) := by
  obtain ⟨P,S,T,hr,ht⟩ := three_planes hq hd
  let A := triple P S T
  have d : 7 ≤ Module.finrank F W := by omega
  let B := A.heads hq d
  obtain ⟨L,hL,hc⟩ := B.exact_lift ρ π hr (by omega)
  exact ⟨P,S,T,L,hr,ht,A.faithful hq d hr,B.y_add,hL,hc⟩

end GI.LogSquared.Classical.Polar
