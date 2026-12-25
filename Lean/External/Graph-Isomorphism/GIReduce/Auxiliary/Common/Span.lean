module

public import GIReduce.Auxiliary.Common.Kernel

@[expose] public section

/-!
# Compute a history span from its generating lifts

The reducing list contains all kernel rows and one common unit per
generator. Product closure takes place in the common algebra.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

namespace Supports.Lifts

variable {R A} [Finite M] {s : R.Supports A} {C : Subalgebra F M}
  (l : s.Lifts C)
variable [DecidableEq F] {m n k t : ℕ}
    (v : Basis (Fin n) F V) (a : Basis (Fin m) F A.coeff)
    (d : Basis (Fin k) F R.D) (b : Basis (Fin t) F M)
variable (rs : List M) (hs : rowSpan F rs = C.toSubmodule)

def start := R.historyRows A v a d b rs ++ l.rows

theorem length : (l.start v a d b rs).length = k + l.pairs.length := by
  rw [start,List.length_append,R.history_length,rows,List.length_map]

include hs in
theorem start_le (U : Submodule F M) :
    rowSpan F (l.start v a d b rs) ≤ U ↔ l.atoms ⊆ U := by
  have hk := R.history_span A v a d b rs hs
  refine ⟨fun h z hz => ?_,fun h => Submodule.span_le.mpr ?_⟩
  · rcases hz with h₁|h₁
    · have he : rowSpan F (R.historyRows A v a d b rs) ≤ U :=
        Submodule.span_le.mpr fun _ ht => h (row_mem (List.mem_append_left _ ht))
      exact he (hk.ge h₁)
    · exact h (row_mem (List.mem_append_right _ h₁))
  · intro z hz
    rcases List.mem_append.mp hz with h₁|h₁
    · exact h (Or.inl (hk.le (row_mem h₁)))
    · exact h (Or.inr h₁)

def spanRows := Products.close b (l.start v a d b rs)

include hs in
theorem span_exact : rowSpan F (l.spanRows v a d b rs) = (s.span C).toSubmodule := by
  apply Products.correct
  · exact (l.start_le v a d b rs hs _).mpr l.subset
  · exact Submodule.mul_le.mpr fun _ hx _ hy => (s.span C).mul_mem hx hy
  · intro U h hm
    have hh := (l.start_le v a d b rs hs U).mp h
    have ho : 1 ∈ U := hh (Or.inl (R.kernel A ⊓ C).one_mem)
    let D := U.toSubalgebra ho (fun _ _ hu hv => hm (Submodule.mul_mem_mul hu hv))
    exact l.generate (D := D) hh

theorem span_size : (l.spanRows v a d b rs).length ≤ t :=
  Products.rounds_length _ _ _

end Supports.Lifts

end Regular

end GI.Auxiliary.Common
