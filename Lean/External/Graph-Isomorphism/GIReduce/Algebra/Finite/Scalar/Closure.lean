module

public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Generating invariant spans by repeated row reduction

Each round adjoins all images of the current rows and recomputes a
basis. The number of separating coordinates bounds both the number of
rounds and the length of each output list.
-/

namespace GI.FiniteAlgebra

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem rank_le_tests (cs : List (V →ₗ[F] F))
    (hc : ∀ x, (∀ c ∈ cs, c x = 0) → x = 0) : finrank F V ≤ cs.length := by
  let t : V →ₗ[F] (Fin cs.length → F) := LinearMap.pi cs.get
  have hi : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change x = 0
    apply hc
    intro c h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact congrFun (LinearMap.mem_ker.mp hx) i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

variable (cs : List (V →ₗ[F] F))
    (ops : List (End F V)) (xs : List V)

def extendRows : List V := xs ++ (ops ×ˢ xs).map fun p => p.1 p.2

theorem extendRows_length :
    (extendRows ops xs).length = xs.length + ops.length * xs.length := by
  simp [extendRows, List.length_product]

theorem extendRows_le (U : Submodule F V) :
    rowSpan F (extendRows ops xs) ≤ U ↔
      rowSpan F xs ≤ U ∧ ∀ T ∈ ops, (rowSpan F xs).map T ≤ U := by
  simp only [rowSpan, Submodule.map_le_iff_le_comap, Submodule.span_le]
  constructor
  · intro h
    refine ⟨fun _ hx => h (List.mem_append_left _ hx), fun T hT x hx => ?_⟩
    exact h (List.mem_append_right _ (List.mem_map.mpr
      ⟨(T,x),List.mem_product.mpr ⟨hT,hx⟩,rfl⟩))
  · rintro ⟨h₁,h₂⟩ x hx
    rcases List.mem_append.mp hx with h | h
    · exact h₁ h
    obtain ⟨⟨T,y⟩,hp,rfl⟩ := List.mem_map.mp h
    exact h₂ T (List.mem_product.mp hp).1 (List.mem_product.mp hp).2

variable [DecidableEq F]

def saturate : ℕ → List V
  | 0 => xs
  | n+1 => echelon (extendRows ops (saturate n)) cs

theorem saturate_length (n : ℕ) : (saturate cs ops xs (n+1)).length ≤ cs.length :=
  echelon_length _ _

variable (hc : ∀ x, (∀ c ∈ cs, c x = 0) → x = 0)
include hc

theorem saturate_step (n : ℕ) :
    rowSpan F (saturate cs ops xs (n+1)) =
      rowSpan F (extendRows ops (saturate cs ops xs n)) :=
  (echelon_correct _ _ (fun z _ => hc z)).1

theorem saturate_contains (n : ℕ) : rowSpan F xs ≤ rowSpan F (saturate cs ops xs n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [saturate_step _ _ _ hc]
    exact ih.trans (((extendRows_le ops _ _).mp le_rfl).1)

theorem saturate_le (U : Submodule F V) (hu : rowSpan F xs ≤ U)
    (hs : ∀ T ∈ ops, U.map T ≤ U) (n : ℕ) : rowSpan F (saturate cs ops xs n) ≤ U := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [saturate_step _ _ _ hc, extendRows_le]
    exact ⟨ih,fun T hT => (Submodule.map_mono ih).trans (hs T hT)⟩

variable [FiniteDimensional F V]

theorem saturate_grows (n : ℕ) :
    n ≤ finrank F (rowSpan F (saturate cs ops xs n)) ∨
    ∀ T ∈ ops, (rowSpan F (saturate cs ops xs n)).map T ≤
      rowSpan F (saturate cs ops xs n) := by
  induction n with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ n ih =>
    let U := rowSpan F (saturate cs ops xs n)
    let W := rowSpan F (saturate cs ops xs (n+1))
    have hw : U ≤ W ∧ ∀ T ∈ ops, U.map T ≤ W :=
      (extendRows_le _ _ _).mp (saturate_step _ _ _ hc n).symm.le
    by_cases he : W ≤ U
    · right
      intro T hT
      exact (Submodule.map_mono he).trans (hw.2 T hT)
    left
    exact (ih.resolve_right fun h => he (saturate_le cs ops xs hc U
      (saturate_contains cs ops xs hc n) h _)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hw.1 he))

theorem saturate_stable :
    ∀ T ∈ ops, (rowSpan F (saturate cs ops xs cs.length)).map T ≤
      rowSpan F (saturate cs ops xs cs.length) := by
  rcases saturate_grows cs ops xs hc cs.length with h | h
  · have he := Submodule.eq_of_le_of_finrank_le
      (le_top : rowSpan F (saturate cs ops xs cs.length) ≤ ⊤) (by
        rw [finrank_top]
        exact (rank_le_tests cs hc).trans h)
    rw [he]
    exact fun _ _ => le_top
  · exact h

omit hc [FiniteDimensional F V] in
theorem Coordinates.echelon_dimension (a : Coordinates F V) :
    (echelon xs a.tests).length = finrank F (rowSpan F xs) := by
  obtain ⟨he,hi⟩ := echelon_correct xs a.tests (fun z _ => a.separates z)
  rw [← he,rowSpan_range,finrank_span_eq_card hi,Fintype.card_fin]

end GI.FiniteAlgebra
