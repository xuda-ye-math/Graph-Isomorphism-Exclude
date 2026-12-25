module

public import GITheory.Algebra.Finite.InnerProduct
public import GITheory.Algebra.Finite.InnerScalars
public import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

/-!
# Inner commutators in finite semisimple rings

Wedderburn–Artin gives matrix blocks over division rings. Each division
ring is finite by a single entry projection from the original ring and
therefore commutative. Pointwise label fixation removes permutations of
the blocks. On each block, cyclicity of the field's unit group makes the
commutator fix the scalars and the matrix units give a conjugating unit.
-/

namespace GI.FiniteAlgebra

universe u

theorem ring_blocks (B : Type u) [Ring B] [Finite B] [IsSemisimpleRing B] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, Field (D i))
      (_ : ∀ i, Finite (D i)), (∀ i, NeZero (d i)) ∧
      Nonempty (B ≃+* Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  obtain ⟨n,D,d,hD,hd,⟨a⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing B
  have hfin (i : Fin n) : Finite (D i) := by
    apply Finite.of_surjective (fun b : B => a b i 0 0)
    intro c
    refine ⟨a.symm (Pi.single i (Matrix.single 0 0 c)), ?_⟩
    simp
  exact ⟨n,D,d,fun i => littleWedderburn (D i),hfin,hd,⟨a⟩⟩

theorem commutator_inner {B : Type*} [Ring B] [Finite B] [IsSemisimpleRing B]
    (e f : B ≃+* B) (he : FixesLabels e) (hf : FixesLabels f) :
    ∃ u : Bˣ, ∀ b, e (f (e.symm (f.symm b))) = (u : B) * b * (↑u⁻¹ : B) := by
  obtain ⟨n,D,d,hD,hfin,hd,⟨a⟩⟩ := ring_blocks B
  apply inner_pullback a e f
  exact InnerProduct.combine _ _ (he.changeRing a) (hf.changeRing a)
    (fun _ g h => InnerMatrix.commutator g h)

end GI.FiniteAlgebra
