module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Blocks

@[expose] public section

/-!
# The visible ambient matrix algebra and the two projections

Every output entry of a product uses two products in the original
algebra and one addition, with factors in the indicated order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Input

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Input Γ x)
include h

theorem matrix_one : Word Γ (fun i => (x i).matrix 1) := by
  apply combine
  intro r s
  by_cases e : r = s
  · apply h.algebra.one.congr
    intro i
    simp only [Matrix.one_apply,ite_eq_left e]
  · apply h.algebra.zero.congr
    intro i
    simp only [Matrix.one_apply,ite_eq_right e]

theorem diagonal (k : Fin 2) :
    Word Γ (fun i => (x i).matrix (Matrix.single k k 1)) := by
  apply combine
  intro r s
  by_cases e : k = r ∧ k = s
  · obtain ⟨rfl,rfl⟩ := e
    apply h.algebra.one.congr
    intro i
    rw [Matrix.single_apply_same]
  · apply h.algebra.zero.congr
    intro i
    rw [Matrix.single_apply,ite_eq_right e]

theorem matrix_mul (M N : ∀ i, (x i).mat) (u : Word Γ (fun i => (x i).matrix (M i)))
    (v : Word Γ (fun i => (x i).matrix (N i))) :
    Word Γ (fun i => (x i).matrix (M i * N i)) := by
  apply combine
  intro r s
  have a (t : Fin 2) := h.algebra.mul (fun i => M i r t) (fun i => N i t s)
    (h.entry M u r t) (h.entry N v t s)
  apply ((stage_ready h.algebra).add _ _ (a 0) (a 1)).congr
  intro i
  rw [Matrix.mul_apply,Fin.sum_univ_two]

theorem ambient : Nonunit.Visible Γ (fun i => (x i).ambient) := by
  have two := Num.const Γ 2
  refine ⟨h.algebra.prime,two.mul (two.mul h.algebra.size),h.matrix_one,?_⟩
  intro β Δ e inc
  exact (h.pull e inc.port inc.value).matrix_mul

end Input


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
