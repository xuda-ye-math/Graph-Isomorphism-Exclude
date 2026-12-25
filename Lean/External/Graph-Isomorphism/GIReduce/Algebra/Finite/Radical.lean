module

public import GIReduce.Algebra.Finite.RowBasis
public import GITheory.Algebra.Finite.Jacobson

@[expose] public section

/-!
# Computing the Jacobson radical from a multiplication basis

In prime dimension `n`, use `n` stages with `n` probes per stage and row
lists of length `n`. Each probe projects along one selected pivot. No stage
ideal, linear extension, module decomposition, or field-search oracle is
an argument to the procedure. A final coordinate scan extracts a basis
over the original coefficient field.
-/

noncomputable section

namespace GI.FiniteAlgebra.Radical

open Module Polynomial

variable {A : Type*} [Ring A] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] {n : ℕ}

def tests (ρ : A →+* Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → A) (j : ℕ) :
    List (A → ZMod p) :=
  (List.finRange n).map fun i x => (D ρ (v i * x)).coeff (j+1)

def rows (ρ : A →+* Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → A) : ℕ → List A
  | 0 => (List.finRange n).map v
  | j+1 => kernelRows (rows ρ v j) (tests ρ v j)

omit [Algebra (ZMod p) A] in
theorem tests_length (ρ : A →+* Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → A) (j : ℕ) :
    (tests ρ v j).length = n := by simp [tests]

theorem rows_length (ρ : A →+* Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → A) (j : ℕ) :
    (rows ρ v j).length = n := by
  induction j with
  | zero => simp [rows]
  | succ j ih => rw [rows, kernelRows_length, ih]

theorem rows_span (ρ : A →+* Matrix (Fin n) (Fin n) (ZMod p))
    (b : Basis (Fin n) (ZMod p) A) (j : ℕ) :
    rowSpan (ZMod p) (rows ρ b j) = (Stage.run ρ j).I.restrictScalars (ZMod p) := by
  induction j with
  | zero =>
    rw [rows, rowSpan_basis]
    rfl
  | succ j ih =>
    let s := Stage.run ρ j
    have h : ∀ f ∈ tests ρ b j, LinearOnSpace (s.I.restrictScalars (ZMod p)) f := by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨s.probe (b i), fun _ _ => rfl⟩
    ext z
    rw [rows, kernelRows_correct h ih.le, ih]
    change z ∈ s.I ∧ _ ↔ z ∈ s.next.I
    rw [s.next_basis b]
    simp [tests]

/-- The left-regular matrix uses only the coordinates of basis products. -/
theorem regular_entry (b : Basis (Fin n) (ZMod p) A) (x : A) (i j : Fin n) :
    regular b x i j = b.repr (x * b j) i := by
  change Algebra.leftMulMatrix b x i j = _
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

def radicalRows (b : Basis (Fin n) (ZMod p) A) : List A := rows (regular b) b n

theorem radicalRows_span (b : Basis (Fin n) (ZMod p) A) :
    rowSpan (ZMod p) (radicalRows b) = (Ring.jacobson A).restrictScalars (ZMod p) := by
  have h := run_eq_jacobson b
  rw [Fintype.card_fin] at h
  rw [radicalRows, rows_span, h]

variable {F : Type*} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
  [Algebra F A] [IsScalarTower (ZMod p) F A] {e : ℕ}

omit [DecidableEq F] in
theorem radicalRows_span_field (b : Basis (Fin n) (ZMod p) A) :
    rowSpan F (radicalRows b) = (Ring.jacobson A).restrictScalars F := by
  have h := radicalRows_span b
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have hm := row_mem (K := ZMod p) (xs := radicalRows b) (x := x) hx
    rw [h] at hm
    exact hm
  · intro x hx
    have hm : x ∈ rowSpan (ZMod p) (radicalRows b) := h ▸ hx
    exact Submodule.span_le_restrictScalars (ZMod p) F {z | z ∈ radicalRows b} hm

def radicalBasis (d : Basis (Fin e) (ZMod p) F) (b : Basis (Fin n) F A) : List A :=
  basisRows b (radicalRows ((d.smulTower b).reindex finProdFinEquiv))

theorem radicalBasis_correct (d : Basis (Fin e) (ZMod p) F) (b : Basis (Fin n) F A) :
    let xs := radicalBasis d b
    xs.length ≤ n ∧ LinearIndependent F xs.get ∧
      rowSpan F xs = (Ring.jacobson A).restrictScalars F := by
  let pb := (d.smulTower b).reindex finProdFinEquiv
  obtain ⟨hlen,hsp,hi⟩ := basisRows_correct b (radicalRows pb)
  exact ⟨hlen,hi,hsp.trans (radicalRows_span_field pb)⟩

end GI.FiniteAlgebra.Radical
