module

public import GIReduce.Auxiliary.Projection.Trial
public import GIReduce.Position.Batches.Induced

@[expose] public section

/-!
# Coefficients preserving the source space

Use the original coefficient basis for the linear system at each
round. The kernel is required on the full space before restriction
to the common cyclic subspace.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

variable [DecidableEq F] {m n : ℕ}
  (a : Basis (Fin m) F A.coeff) (b : Basis (Fin n) F V)
  (rs : List V) {U : Submodule F V} (hr : rowSpan F rs = U)

def kernelRows := (preservingRows a b rs).map A.coeff.val.toLinearMap

theorem kernel_length : (kernelRows a b rs).length = m := by
  rw [kernelRows,List.length_map,preservingRows_length]

include hr in
theorem kernel_span : rowSpan F (kernelRows a b rs) = (A.kernel U).toSubmodule := by
  rw [kernelRows,row_span_map,preservingRows_span a b rs hr]
  ext t
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s.property,hs⟩
  · intro ht
    exact ⟨⟨t,ht.1⟩,ht.2,rfl⟩

namespace Lifts

variable [Finite (RowEnd F V)] (l : A.Lifts U)

def startRows := kernelRows a b rs ++ l.matrices

theorem start_length : (l.startRows a b rs).length = m + l.pairs.length := by
  rw [startRows,List.length_append,kernel_length,matrices,List.length_map]

include hr in
theorem start_le (D : Submodule F (RowEnd F V)) :
    rowSpan F (l.startRows a b rs) ≤ D ↔ l.atoms ⊆ D := by
  have hk := kernel_span a b rs hr
  refine ⟨fun h z hz => ?_,fun h => Submodule.span_le.mpr ?_⟩
  · rcases hz with h₁|h₁
    · have he : rowSpan F (kernelRows a b rs) ≤ D :=
        Submodule.span_le.mpr fun _ ht => h (row_mem (List.mem_append_left _ ht))
      exact he (hk.ge h₁)
    · exact h (row_mem (List.mem_append_right _ h₁))
  · intro z hz
    rcases List.mem_append.mp hz with h₁|h₁
    · exact h (Or.inl (hk.le (row_mem h₁)))
    · exact h (Or.inr h₁)

end Lifts
end Side

end GI.Auxiliary.Projection
