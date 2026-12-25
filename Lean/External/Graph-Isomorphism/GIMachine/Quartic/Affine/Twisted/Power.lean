module

public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.Quartic.Elimination.Size
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Powers and inversion in supplied coordinates

Each inner loop stores just one row. Iterating the p-th power computes
the Frobenius iterates without ever storing a unary exponential.
The inverse test works in noncommutative algebras. Over a field its
solution with default zero is the total inverse.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]

section Ring

variable {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b)
include h

theorem neg (x : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (-x a)) :=
  (sub_row h.prime h.zero hx).congr fun _ => by rw [zero_sub]

theorem add (x y : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a)))
    (hy : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (y a))) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a + y a)) :=
  (sub_row h.prime hx (h.neg y hy)).congr fun _ => by rw [sub_neg_eq_add]

theorem power (x : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a)))
    {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a ^ k a)) := by
  let cs := fun a => (Coordinates.fromBasis (b a)).tests
  let v := fun a (i : ℕ) => row (cs a) (x a ^ i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin fun z => v z.1 z.2
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply (h.product inc (fun z => x z.1 ^ z.2) (fun z => x z.1)
      (Word.input Δ none) (hx.weaken inc)).congr
    intro z
    simp only [v,cs,pow_succ]
  refine Word.iterate (v := v) (h.one.congr fun _ => by simp only [v,cs,pow_zero]) hk step
    ((h.width.add (Num.const _ 1)).add (h.width.mul h.prime)) ?_
  exact fun a i _ => Coeff.vector_length (cs a) (fun c => c (x a ^ i))

theorem frobenius (x : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a)))
    {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a ^ (p a ^ k a))) := by
  let cs := fun a => (Coordinates.fromBasis (b a)).tests
  let v := fun a (i : ℕ) => row (cs a) (x a ^ (p a ^ i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin fun z => v z.1 z.2
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply ((h.weaken inc).power (fun z => x z.1 ^ (p z.1 ^ z.2))
      (Word.input Δ none) (h.prime.weaken inc)).congr
    intro z
    simp only [v,cs,pow_succ,pow_mul]
  refine Word.iterate (v := v) (hx.congr fun _ => by simp only [v,cs,pow_zero,pow_one]) hk step
    ((h.width.add (Num.const _ 1)).add (h.width.mul h.prime)) ?_
  exact fun a i _ => Coeff.vector_length (cs a) (fun c => c (x a ^ (p a ^ i)))

set_option maxHeartbeats 500000 in
theorem rightInverse (x : ∀ a, A a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => Elimination.result (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (b a)).solve (Coordinates.fromBasis (b a))
        (LinearMap.mulLeft (ZMod (p a)) (x a)) 1)) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let k := fun a => (d a).gens.length
  let T := fun a => LinearMap.mulLeft (ZMod (p a)) (x a)
  apply Elimination.solve d d T (fun _ => 1) h.prime h.width h.width h.basis _ h.one
  apply map_rows (l := fun a => (d a).gens) (cs := fun a => (d a).tests)
    (fun a => ⇑(T a)) h.height
  have hy := all_rows (xs := fun a => (d a).gens) (cs := fun a => (d a).tests) h.width h.basis
  exact (h.liftFin k).mul (fun z => x z.1) (fun z => (d z.1).gens.get z.2)
    (hx.liftFin k) hy

end Ring

section Field

variable {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {c : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (L a)}

theorem inverse (h : Visible Γ c) (x : ∀ a, L a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests (x a))) :
    Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests (x a)⁻¹) := by
  let d := fun a => Coordinates.fromBasis (c a)
  let T := fun a => LinearMap.mulLeft (ZMod (p a)) (x a)
  apply (default_zero (fun a => (d a).tests) (fun a => (d a).solve (d a) (T a) 1)
    h.width (h.rightInverse x hx)).congr
  intro a
  apply congrArg (row (d a).tests)
  cases he : (d a).solve (d a) (T a) 1 with
  | none =>
    have hz : x a = 0 := by
      by_contra hn
      exact (d a).solve_none (d a) _ _ he (x a)⁻¹ (mul_inv_cancel₀ hn)
    simp [hz]
  | some y =>
    have hy : x a * y = 1 := (d a).solve_some (d a) _ _ he
    have hn : x a ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hy
      exact zero_ne_one hy
    exact mul_left_cancel₀ hn (hy.trans (mul_inv_cancel₀ hn).symm)

end Field
end GI.RAM.Quartic.Nonunit.Visible
