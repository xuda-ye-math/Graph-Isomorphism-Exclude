module

public import GIReduce.Algebra.Finite.Radical
public import GIMachine.Quartic.Elimination.Data

@[expose] public section

/-!
# Linear probes for the radical filter

At each stage the determinant coefficient is linear on the current
span. A linear extension is used solely to relate the projection
procedure to ordinary row elimination. The procedure only queries
the determinant on the original rows of the stage.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module GI.FiniteAlgebra

section Projection

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

theorem project_congr (f g : V → K) (xs : List V)
    (he : ∀ x ∈ xs, f x = g x) : projectRows f xs = projectRows g xs := by
  have h : xs.find? (fun x => decide (f x ≠ 0)) = xs.find? (fun x => decide (g x ≠ 0)) := by
    apply List.find?_congr
    intro x hx
    rw [he _ hx]
  unfold projectRows
  rw [h]
  split
  · rfl
  next y hy =>
    rw [he _ (List.mem_of_find?_eq_some hy)]
    apply List.map_congr_left
    intro x hx
    rw [he _ hx]

theorem kernel_congr {ι : Type*} (S : Submodule K V) (f : ι → V →ₗ[K] K) (g : ι → V → K)
    (he : ∀ i x, x ∈ S → f i x = g i x)
    (xs : List V) (hs : rowSpan K xs ≤ S) (is : List ι) :
    kernelRows xs (is.map fun i => ⇑(f i)) = kernelRows xs (is.map g) := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    have h := project_congr (f i) (g i) xs (fun x hx => he i x (hs (row_mem hx)))
    simp only [List.map_cons, kernelRows, ← h]
    apply ih
    intro x hx
    exact hs ((projectRows_correct (linearOnSpace_of_linearMap (f i) S) hs x).mp hx).1

end Projection

variable {A : Type} [Ring A] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] {n : ℕ}
    (b : Basis (Fin n) (ZMod p) A) (j : ℕ)

abbrev current := FiniteAlgebra.Radical.rows (FiniteAlgebra.Radical.regular b) b j

theorem current_length : (current b j).length = n := FiniteAlgebra.Radical.rows_length _ _ _

def test (i : Fin n) (x : A) :=
  (FiniteAlgebra.Radical.D (FiniteAlgebra.Radical.regular b) (b i * x)).coeff (j+1)

theorem linearOn (i : Fin n) : LinearOnSpace (rowSpan (ZMod p) (current b j)) (test b j i) := by
  rw [current, FiniteAlgebra.Radical.rows_span]
  exact ⟨(FiniteAlgebra.Radical.Stage.run (FiniteAlgebra.Radical.regular b) j).probe (b i),
    fun _ _ => rfl⟩

def probe (i : Fin n) : A →ₗ[ZMod p] ZMod p := Classical.choose (linearOn b j i).extend

theorem probe_eval (i : Fin n) (x : A) (hx : x ∈ rowSpan (ZMod p) (current b j)) :
    probe b j i x = test b j i x :=
  Classical.choose_spec (linearOn b j i).extend x hx

def equations := (List.finRange n).map (probe b j)

theorem equations_length : (equations b j).length = n := by simp [equations]

theorem equations_kernel :
    kernelRows (current b j) (Elimination.tests (equations b j)) = current b (j+1) := by
  rw [Elimination.tests, equations, List.map_map]
  exact kernel_congr _ _ _ (probe_eval b j) _ le_rfl (List.finRange n)

end GI.RAM.Quartic.Affine.Radical
