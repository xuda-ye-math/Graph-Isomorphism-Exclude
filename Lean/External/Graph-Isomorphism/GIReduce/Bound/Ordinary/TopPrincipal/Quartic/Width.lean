module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Reorder

@[expose] public section

/-!
# Changing the coefficient budget and row order on a cover

Increasing the coefficient budget changes no matrix entries. The two
operations below preserve the kernel inclusion required for an arbitrary
cover. The order of the final labels may come from a list of a different
index type.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Tables Chart.Action

variable {p d ℓ k k' m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

theorem localBudget_mono (w ℓ : ℕ) (h : k ≤ k') :
    localBudget w ℓ k ≤ localBudget w ℓ k' :=
  max_le_max le_rfl (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ h) 30) _)

namespace LocalTable

variable (T : LocalTable N ℓ k) (h : k ≤ k') (e : Fin m ≃ Fin T.plan.chart.count)

def widenField (h : k ≤ k') : LocalTable N ℓ k' :=
  let hn := localBudget_mono N.action.weight ℓ h
  { plan := ⟨T.plan.chart, T.plan.setup, T.plan.limit.trans hn, fun x i =>
      let L := T.plan.localSolve x i
      ⟨L.reply, L.exact, L.short, L.work, L.bound.trans hn⟩⟩
    setup := T.setup
    rows := T.rows
    exact := T.exact }

private theorem solve_eq {u v : ℕ} (C : Chart N) (x : N.VectorPair)
    (i j : Fin C.count) (A : ∀ y l, C.Local y l u) (B : ∀ y l, C.Local y l v)
    (he : ∀ y l, (A y l).reply = (B y l).reply) :
    (C.solve x i j A).reply.data = (C.solve x i j B).reply.data := by
  unfold Chart.solve
  split
  · rfl
  · rename_i g hg
    exact congrArg (Dispatch.Result.shift (C.labels.stabilizer i).subtype g)
      (he (Chart.back x g) i)

theorem widenField_matrix (x : N.VectorPair) (i j : Fin T.plan.chart.count) :
    (T.widenField h).engine.matrix x i j = T.engine.matrix x i j := by
  simp only [Engine.matrix, engine, Chart.Plan.engine, Chart.Plan.cell, widenField]
  apply solve_eq
  intro y l
  rfl

theorem reordered_kernel (fixed : N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker) :
    N.action.left.ker ≤ (T.reordered e).plan.chart.labels.toPerm.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.Perm.ext
  intro i
  apply e.injective
  change e ((T.plan.chart.reorderedAction e).act i g⁻¹) = e i
  exact (T.plan.chart.reordered_act e i g⁻¹).trans
    (Equiv.congr_fun (MonoidHom.mem_ker.mp (fixed hg)) (e i))

end LocalTable
end GI.Vector.Affine.Frame.Coordinate
