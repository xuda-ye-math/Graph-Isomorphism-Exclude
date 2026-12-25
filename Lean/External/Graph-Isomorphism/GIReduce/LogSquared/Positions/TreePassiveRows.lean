module

public import GIReduce.LogSquared.Positions.TreePassiveRun

@[expose] public section

/-!
# Make the local action compatibility for the later row solver explicit
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable (h : Labels A π f) (B : Finset I)

variable [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x : V) (t k : ℕ)

/-- The condition on central kernels in Labels alone does not give this implication. -/
def Through := ∀ i g, f i g = 1 → ∀ v, (A.action i).act g v = v

omit [DecidableEq I] in
theorem through_of_actions (η : ∀ i, LinearRight (A.E i) (T i) (A.V i))
    (he : ∀ i g v, (A.action i).act g v = (η i).act (f i g) v) : Through A f := by
  intro i g hg v
  rw [he,hg,(η i).act_one]

abbrev source := sourceGroup R (corrected A π f h B R) x

abbrev rows := Focus.marksAt A (source A π f h B R x).subtype B t k

theorem kernel_fixes (ht : Through A f) (g : source A π f h B R x)
    (hg : g.val ∈ corrected A π f h B R) (i : Batch.Index A B t k) :
    (rows A π f h B R x t k).act i g = i := by
  have he := ((Discrepancy.batch_iff R.action B (joint A π f h) _).mp hg).1
  apply silent_row
  intro j hj
  exact ht j g.val (congrFun he (⟨j,hj⟩ : B))

theorem row_lock (i : Batch.Index A B t k) (g : source A π f h B R x) :
    g ∈ localGroup (supported π f B) (rows A π f h B R x t k) i ↔
      g.val ∈ A.row i.val ∧ Discrepancy.outside f π B g.val = 1 := by
  rw [← outside_eq,← onRows_stabilizer A B t k i]
  rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

