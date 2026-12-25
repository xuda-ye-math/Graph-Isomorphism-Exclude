module

public import GIReduce.Algebra.Finite.ScalarRestriction

@[expose] public section

/-!
# Choosing an ordered basis over an extension field

In each position keep the vector precisely when it is outside the span
of the strict suffix. Every test is on the original list, so the output
of a previous rank test need not be stored. A test over the extension
field uses all products of the suffix by an ordered prime-field basis.
-/

noncomputable section

namespace GI.FiniteAlgebra.ExtensionRows

open Module
open scoped Classical

variable {F K V : Type} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V] {k : ℕ}

def expand (b : Basis (Fin k) F K) (xs : List V) : List V :=
  Transport.expandRows (Coordinates.fromBasis b).gens xs

omit [Module F V] [IsScalarTower F K V] in
theorem expand_length (b : Basis (Fin k) F K) (xs : List V) :
    (expand b xs).length = xs.length * k := by
  rw [expand,Transport.expandRows_length]
  simp [Coordinates.fromBasis]

theorem expand_span (b : Basis (Fin k) F K) (xs : List V) :
    rowSpan F (expand b xs) = (rowSpan K xs).restrictScalars F :=
  Transport.expandRows_span (Coordinates.fromBasis b) xs

variable (K) in
def retain (xs : List V) (i : Fin xs.length) : List V :=
  if xs.get i ∈ rowSpan K (xs.drop (i.val + 1)) then [] else [xs.get i]

variable (K) in
def select (xs : List V) : List V :=
  (List.finRange xs.length).flatMap (retain K xs)

theorem select_cons (x : V) (xs : List V) :
    select K (x :: xs) =
      if x ∈ rowSpan K xs then select K xs else x :: select K xs := by
  unfold select
  simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  have h : (fun i : Fin xs.length => retain K (x :: xs) i.succ) = retain K xs := by
    funext i
    simp [retain]
  rw [h]
  simp [retain]
  split <;> simp

theorem select_spec (xs : List V) :
    LinearIndependent K (select K xs).get ∧ rowSpan K (select K xs) = rowSpan K xs := by
  induction xs with
  | nil =>
    change LinearIndependent K ([] : List V).get ∧ _
    have : IsEmpty (Fin ([] : List V).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨linearIndependent_empty_type,rfl⟩
  | cons x xs ih =>
    let valid := fun ys : List V => LinearIndependent K ys.get ∧ rowSpan K ys = rowSpan K (x :: xs)
    change valid (select K (x :: xs))
    by_cases hx : x ∈ rowSpan K xs
    · rw [select_cons,ite_eq_left hx]
      unfold valid
      refine ⟨ih.1,?_⟩
      rw [ih.2]
      ext v
      rw [rowSpan_cons]
      exact ⟨fun hv => ⟨0,v,hv,by simp⟩,by
        rintro ⟨a,y,hy,rfl⟩
        exact (rowSpan K xs).add_mem ((rowSpan K xs).smul_mem a hx) hy⟩
    · rw [select_cons,ite_eq_right hx]
      unfold valid
      refine ⟨independent_cons ih.1 (by rw [ih.2]; exact hx),?_⟩
      ext v
      rw [rowSpan_cons,rowSpan_cons,ih.2]

variable (K) in
def basis (a : Coordinates F V) : Basis (Fin (select K a.gens).length) K V :=
  Basis.mk (select_spec a.gens).1 (by
    rw [← rowSpan_range,(select_spec a.gens).2]
    intro x _
    have h : x ∈ rowSpan F a.gens := by rw [a.spans];trivial
    exact (Submodule.span_le_restrictScalars F K _) h)

theorem basis_gens (a : Coordinates F V) :
    (Coordinates.fromBasis (basis K a)).gens = select K a.gens := by
  simp only [Coordinates.fromBasis,basis,Basis.coe_mk]
  exact List.map_get_finRange _

end GI.FiniteAlgebra.ExtensionRows
