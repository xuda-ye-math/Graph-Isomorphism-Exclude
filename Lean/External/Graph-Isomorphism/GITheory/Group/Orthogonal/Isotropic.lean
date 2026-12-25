module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.FieldTheory.ChevalleyWarning

@[expose] public section

/-!
# Isotropic vectors over finite fields

Restrict a quadratic form to three independent vectors. Its polynomial
has total degree at most two. Chevalley–Warning then rules out the
origin as its unique zero, uniformly in all characteristics.
-/

namespace GI.Orthogonal

open QuadraticMap MvPolynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private noncomputable def term (i j : Fin 3) (a : F) : MvPolynomial (Fin 3) F :=
  X i * X j * C a

private theorem degree_term (i j : Fin 3) (a : F) :
    (term i j a).totalDegree ≤ 2 := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_mul _ _).trans (by simp)

private noncomputable def polynomial (Q : QuadraticForm F V) (v : Fin 3 → V) :=
  term 0 0 (Q (v 0)) + term 1 1 (Q (v 1)) + term 2 2 (Q (v 2)) +
  term 0 1 (polar Q (v 0) (v 1)) + term 0 2 (polar Q (v 0) (v 2)) +
  term 1 2 (polar Q (v 1) (v 2))

private theorem degree (Q : QuadraticForm F V) (v : Fin 3 → V) :
    (polynomial Q v).totalDegree < Fintype.card (Fin 3) := by
  apply lt_of_le_of_lt _ (show 2 < Fintype.card (Fin 3) by decide)
  unfold polynomial
  have plus {a b : MvPolynomial (Fin 3) F} (ha : a.totalDegree ≤ 2)
      (hb : b.totalDegree ≤ 2) : (a+b).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le ha hb)
  apply plus; apply plus; apply plus; apply plus; apply plus
  all_goals exact degree_term _ _ _

private theorem evaluate (Q : QuadraticForm F V) (v : Fin 3 → V) (a : Fin 3 → F) :
    eval a (polynomial Q v) = Q (∑ i, a i • v i) := by
  rw [Fin.sum_univ_three,QuadraticMap.map_add Q,QuadraticMap.map_add Q]
  simp only [polynomial,term,eval_X,eval_C,map_add,map_mul,QuadraticMap.map_smul,
    polar_add_left,polar_smul_left,polar_smul_right,smul_eq_mul]
  ring

theorem isotropic [Finite F] [Finite V] (Q : QuadraticForm F V)
    (hd : 3 ≤ Module.finrank F V) : ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let v := Module.finBasis F V ∘ Fin.castLE hd
  have hi : LinearIndependent F v :=
    (Module.finBasis F V).linearIndependent.comp _ (Fin.castLE_injective hd)
  let p := ringChar F
  let _ : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  have hp := CharP.char_is_prime_of_pos F p
  have hdvd := char_dvd_card_solutions p (degree Q v)
  by_contra! h
  let S := {x : Fin 3 → F // eval x (polynomial Q v) = 0}
  have he (x : S) : x.val = 0 := by
    have hx := x.property
    rw [evaluate] at hx
    have hz : (∑ i, x.val i • v i) = 0 := by
      by_contra hn
      exact h _ hn hx
    exact funext ((Fintype.linearIndependent_iff.mp hi) x.val hz)
  let _ : Unique S :=
    { default := ⟨0, by rw [evaluate]; simp⟩
      uniq := fun x => Subtype.ext (he x) }
  exact hp.out.not_dvd_one ((Fintype.card_unique (α := S)) ▸ hdvd)

end GI.Orthogonal
