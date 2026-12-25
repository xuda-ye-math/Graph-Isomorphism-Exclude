module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Slice

@[expose] public section

/-!
# Isolating a matrix factor by commuting with the others

The coefficient computed with two matrix units commutes with
all the factors. Their join is the full endomorphism algebra,
so every such coefficient is a scalar.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Slice

open Module

variable {F X : Type} [Field F] [AddCommGroup X] [Module F X] {n : ℕ}
    (f : Matrix (Fin n) (Fin n) F →ₐ[F] End F X)

variable {I : Type} (A : I → Subalgebra F (End F X)) (j : I)
    (hc : ∀ i k, i ≠ k → ∀ a ∈ A i, ∀ b ∈ A k, Commute a b)
    (hf : (⨆ i, A i) = ⊤) (he : f.range = A j)
    (z : End F X) (hz : ∀ i, j ≠ i → ∀ b ∈ A i, Commute z b)

include hc hf he hz

private theorem scalar (r s : Fin n) :
    coefficient f z r s ∈ Subalgebra.center F (End F X) := by
  let x := coefficient f z r s
  have h : ⊤ ≤ Subalgebra.centralizer F ({x} : Set (End F X)) := by
    rw [← hf]
    apply iSup_le
    intro i y hy
    apply (Subalgebra.mem_centralizer_iff _).mpr
    rintro _ (rfl : _ = x)
    by_cases e : j = i
    · rw [← e,← he] at hy
      obtain ⟨w,rfl⟩ := hy
      exact (commutes f z r s w).eq
    have hu (a b : Fin n) : Commute (unitAt f a b) y :=
      hc j i e _ (he.le (show unitAt f a b ∈ f.range from ⟨_,rfl⟩)) y hy
    change (∑ k, unitAt f k r * z * unitAt f s k) * y =
      y * ∑ k, unitAt f k r * z * unitAt f s k
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (((hu k r).mul_left (hz i e y hy)).mul_left (hu s k)).eq
  exact Subalgebra.mem_center_iff.mpr fun y =>
    ((Subalgebra.mem_centralizer_iff F).mp
      (h (show y ∈ (⊤ : Subalgebra F (End F X)) from Algebra.mem_top)) _ rfl).symm

theorem isolate : z ∈ A j := by
  apply he.le
  apply recover
  intro r s
  obtain ⟨c,hc⟩ := Algebra.IsCentral.out (scalar f A j hc hf he z hz r s)
  exact hc ▸ f.range.algebraMap_mem c

end GI.Vector.Coordinates.ChiefSection.Slice

