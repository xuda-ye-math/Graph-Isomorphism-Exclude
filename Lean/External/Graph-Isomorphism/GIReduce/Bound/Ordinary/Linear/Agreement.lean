module

public import GIReduce.Bound.Ordinary.Linear.Internal

@[expose] public section

/-!
# Verifying agreement before descending

An untrusted raw reply may be incomplete or malformed. The return path
needs only agreement modulo the current upper subgroup in order to run.
This property has an explicit finite test on the representative and
the generators. Completeness enters only in the correctness proof.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

theorem coset_le {G : Type} [Group G] (a : GeneratorCoset G) (K : Subgroup G) :
    a.solutions ⊆ (K : Set G) ↔ a.rep ∈ K ∧ ∀ g ∈ a.generators, g ∈ K := by
  constructor
  · intro h
    have hw : a.rep ∈ K := h (mem_rightSet_self _ _)
    refine ⟨hw,fun g hg => ?_⟩
    have he : g * a.rep ∈ a.solutions := by
      rw [GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
      exact Subgroup.subset_closure hg
    exact (mul_inv_cancel_right g a.rep) ▸ K.mul_mem (h he) (K.inv_mem hw)
  rintro ⟨hw,hg⟩ y hy
  have hi : listGroup a.generators ≤ K :=
    (Subgroup.closure_le _).mpr fun g h => hg g h
  have hu : y * a.rep⁻¹ ∈ K := hi (mem_rightSet.mp hy)
  exact (inv_mul_cancel_right y a.rep) ▸ K.mul_mem hu hw

variable {d : ℕ} (t : TopQuestion d) (U : Slice t.J)

def agrees (a : GeneratorCoset (t.Source × t.Source)) :=
  ∀ y ∈ a.solutions, t.quotient U y.1 = t.quotient U y.2

theorem agrees_iff (a : GeneratorCoset (t.Source × t.Source)) :
    t.agrees U a ↔ t.quotient U a.rep.1 = t.quotient U a.rep.2 ∧
    ∀ y ∈ a.generators, t.quotient U y.1 = t.quotient U y.2 :=
  coset_le a (equalPairs (t.quotient U) (t.quotient U))

instance agrees_decidable (a : GeneratorCoset (t.Source × t.Source)) :
    Decidable (t.agrees U a) :=
  letI := U.membership
  decidable_of_iff _ (t.agrees_iff U a).symm

theorem agree_exact {t : TopQuestion d} {U : Slice t.J} (z : t.AtSlice U)
    {a : GeneratorCoset (t.Source × t.Source)} (h : z.data.answer = some a) :
    t.agrees U a := by
  intro y hy
  have hm : y ∈ answers z.data.answer := h.symm ▸ hy
  exact ((z.exact y).mp hm).2.2

end GI.Faithful.TopQuestion
