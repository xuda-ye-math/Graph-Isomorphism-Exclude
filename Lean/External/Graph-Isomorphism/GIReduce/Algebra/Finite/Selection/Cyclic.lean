module

public import GITheory.Algebra.Finite.Solvable.Cyclic
public import GIReduce.Algebra.Finite.Selection.Common
public import GIReduce.Algebra.Finite.Scalar.Carries

@[expose] public section

/-!
# Computing one cyclic submodule

Evaluate the operator rows on the first nonzero generator. A row
reduction both bounds the size of the output cut and tests whether
the span is the entire space.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)

theorem commutes (ha : N.Abelian) : IsMulCommutative N.action.operators :=
  Algebra.isMulCommutative_adjoin (ZMod p) (by
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ _
    exact ha g (Subgroup.mem_top _) h (Subgroup.mem_top _))

theorem finite_operators : Finite N.action.operators := Module.finite_of_finite (ZMod p)

def nonzero (hn : 0 < N.dimension) : {v : N.V // v ≠ 0} := by
  let xs := echelon N.coords.gens N.coords.tests
  let i : Fin xs.length := ⟨0,hn⟩
  exact ⟨xs.get i,(echelon_correct N.coords.gens N.coords.tests
    (fun x _ => N.coords.separates x)).2.ne_zero i⟩

variable (d : Coordinates (ZMod p) N.action.operators)

def cyclicRows (v : N.V) : List N.V :=
  echelon (d.gens.map (N.action.evaluate v)) N.coords.tests

theorem cyclic_exact (v : N.V) :
    rowSpan (ZMod p) (N.cyclicRows d v) = (N.action.evaluate v).range := by
  rw [cyclicRows,(echelon_correct _ _ (fun x _ => N.coords.separates x)).1,
    Coordinates.rowSpan_image,d.spans,Submodule.map_top]

theorem cyclic_length (v : N.V) : (N.cyclicRows d v).length ≤ N.coords.tests.length :=
  echelon_length _ _

theorem cyclic_full (v : N.V) :
    (N.cyclicRows d v).length = N.dimension ↔ (N.action.evaluate v).range = ⊤ := by
  rw [cyclicRows,N.coords.echelon_dimension,Coordinates.rowSpan_image,d.spans,Submodule.map_top,
    N.dimension_eq]
  exact ⟨Submodule.eq_top_of_finrank_eq,fun he => by rw [he,finrank_top]⟩

def cyclicChoice (hn : 0 < N.dimension) (ha : N.Abelian) [IsDomain N.action.operators] :
    N.SimpleChoice := by
  let v := N.nonzero hn
  by_cases h : (N.cyclicRows d v.val).length = N.dimension
  · have := N.finite_operators
    exact .base ⟨N.dimension_pos_iff.mp hn,fun g k => ha g (Subgroup.mem_top _) k (Subgroup.mem_top _),
      N.action.cyclic_simple _ ((N.cyclic_full d v.val).mp h)⟩
  · refine .cut ⟨N.cyclicRows d v.val,?_,?_,?_⟩
    · rw [N.cyclic_exact]
      exact N.action.cyclic_stable _
    · rw [N.cyclic_exact]
      intro he
      exact v.property (LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) 1)
    · rw [N.cyclic_exact]
      exact fun he => h ((N.cyclic_full d v.val).mpr he)

end GI.FiniteAlgebra.Dispatch.Frame
