module

public import GIReduce.Algebra.Finite.Transport.End
public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate

@[expose] public section

/-!
# A deterministic intertwiner over the original field

The input is an ordered list of pairs of endomorphisms. For each
pair we evaluate the difference on every coordinate of the full
endomorphism algebra. The nullspace therefore imposes all equations
simultaneously. Its first independent row is nonzero whenever such
a solution exists. The output for a trivial nullspace is zero.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Intertwiner

open Module GI.FiniteAlgebra

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : Coordinates F V) (l : List (End F V × End F V))

def Solves (T : End F V) := ∀ t ∈ l, T * t.1 = t.2 * T

def difference (t : End F V × End F V) : End F V →ₗ[F] End F V :=
  LinearMap.mulRight F t.1 - LinearMap.mulLeft F t.2

def checks : List (End F V →ₗ[F] F) :=
  (l ×ˢ a.endomorphisms.tests).map fun z => z.2.comp (difference z.1)

def tests : List (End F V → F) := (checks a l).map fun c : End F V →ₗ[F] F => ⇑c

theorem count : (checks a l).length = l.length * a.endomorphisms.tests.length := by
  rw [checks,List.length_map,List.length_product]

variable [DecidableEq F]

def nullspace := kernelRows a.endomorphisms.gens (tests a l)

def basis := echelon (nullspace a l) a.endomorphisms.tests

def solve := (basis a l).headD 0

theorem feasible (T : End F V) :
    T ∈ rowSpan F (nullspace a l) ↔ Solves l T := by
  have lin : ∀ c ∈ tests a l, LinearOnSpace (rowSpan F a.endomorphisms.gens) c := by
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact linearOnSpace_of_linearMap d _
  rw [nullspace,kernelRows_correct lin le_rfl,a.endomorphisms.spans]
  constructor
  · intro h t ht
    apply sub_eq_zero.mp
    apply a.endomorphisms.separates
    intro c hc
    exact h.2 _ (List.mem_map.mpr ⟨c.comp (difference t),
      List.mem_map.mpr ⟨(t,c),List.mem_product.mpr ⟨ht,hc⟩,rfl⟩,rfl⟩)
  intro h
  refine ⟨Submodule.mem_top,?_⟩
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨⟨t,f⟩,ht,rfl⟩ := List.mem_map.mp hc
  change f (T * t.1 - t.2 * T) = 0
  rw [h _ (List.mem_product.mp ht).1,sub_self,map_zero]

theorem solve_spec : Solves l (solve a l) ∧
    (solve a l ≠ 0 ↔ ∃ T, T ≠ 0 ∧ Solves l T) := by
  obtain ⟨span,lin⟩ := echelon_correct (nullspace a l) a.endomorphisms.tests
    (fun z _ => a.endomorphisms.separates z)
  have eq (T : End F V) : Solves l T ↔ T ∈ rowSpan F (basis a l) := by
    rw [basis,span,feasible]
  have h : Solves l (solve a l) := by
    rw [eq,solve]
    cases basis a l with
    | nil => exact Submodule.zero_mem _
    | cons => exact row_mem List.mem_cons_self
  refine ⟨h,fun hn => ⟨_,hn,h⟩,?_⟩
  rintro ⟨T,hT,ht⟩
  have hx := (eq T).mp ht
  change LinearIndependent F (basis a l).get at lin
  unfold solve
  generalize basis a l = ys at lin hx ⊢
  cases ys with
  | nil => exact (hT (by simpa [rowSpan] using hx)).elim
  | cons t ts => exact lin.ne_zero (⟨0,by simp⟩ : Fin (t :: ts).length)

end GI.RAM.First.Quartic.Inflation.Affine.Intertwiner
