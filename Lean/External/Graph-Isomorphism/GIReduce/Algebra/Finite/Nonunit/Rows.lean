module

public import GITheory.Algebra.Finite.Nonunit.Correct
public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Linear systems for Frobenius intertwiners

The system uses one equation per field generator and ambient probe.
The zero-th system also computes the full centralizer of the subfield.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)
  [DecidableEq K] (a : Coordinates K B) (c : Coordinates K L)

def equations (q i : ℕ) : List (B → K) :=
  (c.gens ×ˢ a.tests).map fun z => fun y => z.2 (y * φ z.1 - φ (z.1 ^ (q^i)) * y)

def rows (q i : ℕ) := kernelRows a.gens (equations φ a c q i)

omit [DecidableEq K] in
theorem equations_length (q i : ℕ) :
    (equations φ a c q i).length = c.gens.length * a.tests.length := by
  rw [equations,List.length_map,List.length_product]

theorem rows_length (q i : ℕ) : (rows φ a c q i).length = a.gens.length :=
  kernelRows_length _ _

theorem rows_spec [Finite K] {q : ℕ} (hq : q = Nat.card K) (i : ℕ) (y : B) :
    y ∈ rowSpan K (rows φ a c q i) ↔ Twist φ i y := by
  subst q
  have ht (f : B → K) (h : f ∈ equations φ a c (Nat.card K) i) : LinearOnSpace ⊤ f := by
    obtain ⟨⟨v,t⟩,_,rfl⟩ := List.mem_map.mp h
    exact linearOnSpace_of_linearMap (t.comp
      (LinearMap.mulRight K (φ v) - LinearMap.mulLeft K (φ (v ^ (Nat.card K ^ i))))) _
  rw [rows,kernelRows_correct ht le_top,a.spans,and_iff_right Submodule.mem_top]
  constructor
  · intro h
    let T := (LinearMap.mulLeft K y).comp φ.toLinearMap -
      (LinearMap.mulRight K y).comp (φ.comp (frobPower K L i)).toLinearMap
    have he (v : L) : T v = y * φ v - φ (v ^ (Nat.card K ^ i)) * y := by
      change y * φ v - φ (frobPower K L i v) * y = _
      rw [frobPower_apply]
    have hh (v : L) (hv : v ∈ c.gens) : T v = 0 := by
      rw [he]
      apply a.separates
      intro t hp
      exact h _ (List.mem_map.mpr ⟨(v,t),List.mem_product.mpr ⟨hv,hp⟩,rfl⟩)
    intro v
    exact sub_eq_zero.mp ((he v).symm.trans (c.zero_of_gens T hh v))
  · intro h f hf
    obtain ⟨⟨v,t⟩,_,rfl⟩ := List.mem_map.mp hf
    simp only [h v,sub_self,map_zero]

variable {R : Type*} [AddCommGroup R] [Module K R]

def witness (d : Coordinates K R) (xs : List R) : Option R :=
  xs.find? fun x => d.tests.any fun t => decide (t x ≠ 0)

theorem witness_some (d : Coordinates K R) {xs : List R} {x : R}
    (h : witness d xs = some x) : x ∈ xs ∧ x ≠ 0 := by
  have hi := List.find?_some h
  simp only [List.any_eq_true,decide_eq_true_eq] at hi
  obtain ⟨t,_,ht⟩ := hi
  refine ⟨List.mem_of_find?_eq_some h,fun he => ht ?_⟩
  rw [he,map_zero]

theorem witness_none (d : Coordinates K R) {xs : List R}
    (h : witness d xs = none) : rowSpan K xs = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  intro x hx
  change x = 0
  apply d.separates
  intro t ht
  by_contra hn
  exact List.find?_eq_none.mp h x hx (List.any_eq_true.mpr ⟨t,ht,decide_eq_true hn⟩)

end GI.FiniteAlgebra.Nonunit
