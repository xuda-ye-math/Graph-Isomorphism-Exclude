module

public import GIReduce.Algebra.Finite.Solve
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-!
# A centralizer basis by homogeneous equations

For each specified algebra element, probe all coordinates of the
commutator with an unknown element. The resulting basis is taken from
the computed rows and uses no abstract vector-space basis selection.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n t : ℕ}

def commutatorMap (K : Type*) [Field K] [Algebra K A] (g : A) : A →ₗ[K] A :=
  LinearMap.mulLeft K g - LinearMap.mulRight K g

theorem commutatorMap_apply (g x : A) : commutatorMap K g x = g*x - x*g := rfl

variable (b : Basis (Fin n) K A) (g : Fin t → A)

def centralTests : List (A → K) :=
  ((List.finRange t) ×ˢ (List.finRange n)).map fun z =>
    ⇑((b.coord z.2).comp (commutatorMap K (g z.1)))

theorem centralTests_length : (centralTests b g).length = t*n := by simp [centralTests, List.length_product]

theorem centralTests_exact (x : A) :
    (∀ c ∈ centralTests b g, c x = 0) ↔ x ∈ Subalgebra.centralizer K (Set.range g) := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨i,rfl⟩
    apply sub_eq_zero.mp
    apply b.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    exact h _ (List.mem_map.mpr ⟨(i,j), by simp, rfl⟩)
  · intro h c hc
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hc
    rw [LinearMap.comp_apply, commutatorMap_apply, h (g i) (Set.mem_range_self _), sub_self,
      map_zero]

variable [DecidableEq K]

def centralRows : List A :=
  basisRows b (kernelRows ((List.finRange n).map b) (centralTests b g))

theorem centralRows_correct :
    let xs := centralRows b g
    xs.length ≤ n ∧ LinearIndependent K xs.get ∧
      rowSpan K xs = (Subalgebra.centralizer K (Set.range g)).toSubmodule := by
  have h (c : A → K) (hc : c ∈ centralTests b g) : LinearOnSpace ⊤ c := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    exact linearOnSpace_of_linearMap _ _
  obtain ⟨hl,he,hi⟩ := basisRows_correct b
    (kernelRows ((List.finRange n).map b) (centralTests b g))
  refine ⟨hl,hi,he.trans ?_⟩
  ext x
  rw [kernelRows_correct h le_top, rowSpan_basis, centralTests_exact]
  exact and_iff_right Submodule.mem_top

def centralBasis : Basis (Fin (centralRows b g).length) K
    (Subalgebra.centralizer K (Set.range g)) :=
  (Basis.span (centralRows_correct b g).2.1).map (LinearEquiv.ofEq _ _
    ((rowSpan_range _).symm.trans (centralRows_correct b g).2.2))

theorem centralBasis_apply (i : Fin (centralRows b g).length) :
    (centralBasis b g i).val = (centralRows b g).get i := by
  rw [centralBasis, Basis.map_apply, Basis.span_apply]
  rfl

end GI.FiniteAlgebra
