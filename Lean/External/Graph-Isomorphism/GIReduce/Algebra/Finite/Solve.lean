module

public import GIReduce.Algebra.Finite.RowBasis

@[expose] public section

/-!
# Linear equations with redundant coordinates

A list of spanning vectors and a separating list of scalar probes suffice.
This permits quotient calculations without an assumed quotient basis.
The algorithm homogenizes the equation, projects to the joint kernel,
and normalizes the first row with nonzero first coordinate.
-/

namespace GI.FiniteAlgebra

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

structure Coordinates (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  gens : List V
  tests : List (V →ₗ[K] K)
  spans : rowSpan K gens = ⊤
  separates : ∀ z, (∀ c ∈ tests, c z = 0) → z = 0

namespace Coordinates

noncomputable def fromBasis {n : ℕ} (b : Basis (Fin n) K V) : Coordinates K V where
  gens := (List.finRange n).map b
  tests := (List.finRange n).map b.coord
  spans := rowSpan_basis b
  separates z h := b.ext_elem fun i => by
    rw [map_zero, Finsupp.zero_apply]
    exact h (b.coord i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem zero_of_gens (a : Coordinates K V) (T : V →ₗ[K] W)
    (h : ∀ z ∈ a.gens, T z = 0) : ∀ z, T z = 0 := by
  have hk : rowSpan K a.gens ≤ T.ker :=
    Submodule.span_le.mpr fun z hz => LinearMap.mem_ker.mpr (h z hz)
  rw [a.spans] at hk
  exact fun _ => LinearMap.mem_ker.mp (hk Submodule.mem_top)

def augmented (a : Coordinates K V) : List (K × V) :=
  (1,0) :: a.gens.map (LinearMap.inr K K V)

theorem rowSpan_image (T : V →ₗ[K] W) (xs : List V) :
    rowSpan K (xs.map T) = Submodule.map T (rowSpan K xs) := by
  rw [rowSpan, rowSpan, Submodule.map_span]
  congr 1
  ext x
  exact List.mem_map

theorem augmented_spans (a : Coordinates K V) : rowSpan K a.augmented = ⊤ := by
  apply top_unique
  rintro ⟨c,v⟩ _
  rw [augmented, rowSpan_cons, rowSpan_image, a.spans, Submodule.map_top]
  exact ⟨c,(0,v),LinearMap.mem_range.mpr ⟨v,rfl⟩,by simp [Prod.smul_mk]⟩

variable [DecidableEq K] (a : Coordinates K V) (d : Coordinates K W)

def homogeneous (T : V →ₗ[K] W) (b : W) : K × V →ₗ[K] W :=
  T.comp (LinearMap.snd K K V) - (LinearMap.fst K K V).smulRight b

def solutionRows (T : V →ₗ[K] W) (b : W) : List (K × V) :=
  kernelRows a.augmented (d.tests.map fun (c : W →ₗ[K] K) => ⇑(c.comp (homogeneous T b)))

theorem solutionRows_correct (T : V →ₗ[K] W) (b : W) (z : K × V) :
    z ∈ rowSpan K (solutionRows a d T b) ↔ T z.2 = z.1 • b := by
  let fs := d.tests.map fun (c : W →ₗ[K] K) => ⇑(c.comp (homogeneous T b))
  have h (f : K × V → K) (hf : f ∈ fs) : LinearOnSpace ⊤ f := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  rw [solutionRows, kernelRows_correct h le_top, a.augmented_spans]
  constructor
  · rintro ⟨_,hs⟩
    apply sub_eq_zero.mp
    change homogeneous T b z = 0
    exact d.separates _ fun c hc => hs _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro hz
    have he : homogeneous T b z = 0 := sub_eq_zero.mpr hz
    refine ⟨Submodule.mem_top, fun f hf => ?_⟩
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact (congrArg c he).trans (map_zero c)

theorem solutionRows_length (T : V →ₗ[K] W) (b : W) :
    (solutionRows a d T b).length = a.gens.length + 1 := by
  rw [solutionRows, kernelRows_length, augmented, List.length_cons, List.length_map]

def solve (T : V →ₗ[K] W) (b : W) : Option V :=
  ((solutionRows a d T b).find? fun z => decide (z.1 ≠ 0)).map fun z => z.1⁻¹ • z.2

theorem solve_some (T : V →ₗ[K] W) (b : W) {v : V} (h : solve a d T b = some v) :
    T v = b := by
  unfold solve at h
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  have hn := List.find?_some hz
  simp only [decide_eq_true_eq] at hn
  have he := (solutionRows_correct a d T b z).mp (row_mem (List.mem_of_find?_eq_some hz))
  rw [map_smul, he, inv_smul_smul₀ hn]

theorem solve_none (T : V →ₗ[K] W) (b : W) (h : solve a d T b = none) : ∀ v, T v ≠ b := by
  unfold solve at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have hk : rowSpan K (solutionRows a d T b) ≤ (LinearMap.fst K K V).ker := by
    apply Submodule.span_le.mpr
    intro z hz
    exact LinearMap.mem_ker.mpr (of_not_not fun hne => h z hz (decide_eq_true hne))
  intro v hv
  have hm := (solutionRows_correct a d T b (1,v)).mpr (by simp [hv])
  exact one_ne_zero (LinearMap.mem_ker.mp (hk hm))

theorem solve_getD (T : V →ₗ[K] W) (b : W) (h : ∃ v, T v = b) :
    T ((solve a d T b).getD 0) = b := by
  cases he : solve a d T b with
  | none => exact (solve_none a d T b he h.choose h.choose_spec).elim
  | some v => exact solve_some a d T b he

end Coordinates
end GI.FiniteAlgebra
