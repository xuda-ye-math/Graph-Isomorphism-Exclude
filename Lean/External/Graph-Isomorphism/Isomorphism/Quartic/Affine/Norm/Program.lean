module

public import Isomorphism.Quartic.Affine.Norm.Source
public import GIMachine.Quartic.Affine.Factor.Roots
public import GIMachine.Quartic.Elimination.Size
public import GIReduce.Query.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A physical norm-preimage program with a dimension bound

The constants are uniform over all finite-field towers. The only
parameter charged in the final monomial is the sum of the characteristic
and the top dimension. Correctness is stated for the very same row that
the machine delivers.
-/

noncomputable section

namespace GI.RAM.Quartic

open Module GI.FiniteAlgebra Formula First.Labels Nonunit
open Affine.Radical (table table_eq block basisTests basisTests_length)

theorem Nonunit.normPreimageCompiler : NormPreimage :=
  normPreimage_of_roots binomialRoots

namespace Norm

def capacity (n : ℕ) :=
  let h := n + 1
  let v := h + n * n
  let t := h + n * (h + n * v)
  h + (h + (h + (h + (2 * t + 1 + v))))

theorem capacity_poly : Poly capacity := by
  have h := Poly.input.add (Poly.const 1)
  have v := h.add (Poly.input.mul Poly.input)
  have t := h.add (Poly.input.mul (h.add (Poly.input.mul v)))
  exact h.add (h.add (h.add (h.add ((((Poly.const 2).mul t).add (Poly.const 1)).add v))))

namespace Source

variable (s : Source)

theorem table_bound :
    (table s.b).length ≤ s.e + 1 + s.e * Elimination.capacity s.p s.e s.e := by
  rw [table_eq,List.length_append,Codec.nat_length]
  apply Nat.add_le_add_left
  conv_rhs => lhs; rw [← List.length_finRange (n := s.e)]
  apply Query.flatMap_length_le
  intro i _
  simpa only [Elimination.capacity,block,Coeff.finMatrix,List.length_finRange] using
    Coeff.matrix_length (List.finRange s.e) (List.finRange s.e)
      (FiniteAlgebra.Radical.regular s.b (s.b i)).transpose

theorem target_bound (x : s.Lˣ) :
    (unitWord s.b x).length ≤ s.e + 1 + s.e * s.p := by
  have h := Coeff.vector_length (basisTests s.b) (fun c => c (x : s.L))
  rw [basisTests_length] at h
  exact h

theorem input_bound : s.input.length ≤ capacity (s.p + s.e) := by
  have hi : s.i ≤ s.e := (Nat.le_mul_of_pos_right s.i
    (show 0 < s.m from finrank_pos)).trans_eq s.dimensions
  have hm : s.m ≤ s.e := (Nat.le_mul_of_pos_left s.m
    (show 0 < s.i from finrank_pos)).trans_eq s.dimensions
  simp only [input,List.length_append,Codec.nat_length,pair_length]
  have step := Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 s.table_bound) 1)
    (s.target_bound (includeUnits s.K s.L s.v))
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left step _) _) _) _)
  unfold capacity Elimination.capacity
  dsimp only
  gcongr <;> omega

end Source

/-- A single program family indexed only by the free-register threshold. -/
theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (s : Source) (t : State), First.high k t →
      RunsTo (P k) (t.set 0 s.input) (t.set 0 (unitWord s.b s.answer))
        (A * (s.p + s.e + 1)^b) ∧ Algebra.norm s.K (s.answer : s.L) = (s.v : s.K) := by
  obtain ⟨P,C,d,run⟩ := Transform.program (x := Source.input)
    (y := Source.output) (Source.transform binomialRoots)
  have cost : Poly (fun n => C * (n+1)^d) := ⟨C,d,fun _ => le_rfl⟩
  obtain ⟨A,b,bound⟩ := cost.comp capacity_poly
  refine ⟨P,A,b,fun k s t ht => ⟨(run k s t ht).mono ?_,s.correct⟩⟩
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (Nat.add_le_add_right s.input_bound 1) d)).trans (bound _)

end Norm
end GI.RAM.Quartic
