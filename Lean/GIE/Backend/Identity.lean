module

public import GIE.Backend.Refine
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # Reading a stabilizer or a witness from a complete fiber -/

noncomputable section
namespace GIE.Backend

open GI GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation

variable {G : Type} [Group G] {X : Set G} {v : ℕ}

theorem _root_.GIE.Fiber.stabilizer (a : Fiber X v) (hx : 1 ∈ X) :
    (Solvable.generators a.answer).length ≤ v ∧ ∀ g, g ∈ listGroup (Solvable.generators a.answer) ↔ g ∈ X := by
  have p := a.exact
  cases e : a.answer with
  | none =>
    rw [← p,e] at hx
    exact False.elim hx
  | some z =>
    refine ⟨a.short _ e,?_⟩
    rw [e] at p
    have hm : z.rep⁻¹ ∈ listGroup z.generators := by
      rw [← p] at hx
      have hy : 1 ∈ z.solutions := hx
      simpa only [GeneratorCoset.solutions,mem_rightSet,one_mul] using hy
    intro g
    rw [← p]
    change g ∈ listGroup z.generators ↔ g * z.rep⁻¹ ∈ listGroup z.generators
    exact ⟨fun hg => Subgroup.mul_mem _ hg hm,fun hg => by
      simpa using Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hm)⟩

theorem _root_.GIE.Fiber.witness (a : Fiber X v) :
    (∀ z, a.answer = some z → z.rep ∈ X) ∧ (a.answer = none ↔ ¬ X.Nonempty) := by
  have p := a.exact
  have h : ∀ z, a.answer = some z → z.rep ∈ X := by
    intro z e
    rw [← p,e]
    exact mem_rightSet_self _ _
  refine ⟨h,fun he => ?_,fun hn => ?_⟩
  · rw [← p,he]
    exact Set.not_nonempty_empty
  · cases e : a.answer with
    | none => rfl
    | some z => exact (hn ⟨_,h z e⟩).elim

end GIE.Backend
