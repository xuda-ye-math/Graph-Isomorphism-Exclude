module

public import GIReduce.Vector.Affine.SingleExponential.Policy
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Rows

@[expose] public section

/-!
# The chart table on a relative cover

The original row numbering keeps the measure and each silent subgroup
unchanged under descent to a relative presentation.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal

variable {p d a n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} {w : x.Seed} {i : w.Index}

namespace Service

variable (L : Service a w i) (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

include hs hn in
theorem ordinary_measure (hz : M.Bounds n) :
    L.ordinaryTable.measure (Homogeneous.Relative.presentation M) ≤
      fullTableSize.eval (Scales.mk d).P n := by
  change _ ≤ (Scales.mk d).P ^ 0 * n ^ (12*14)
  rw [pow_zero,one_mul,Nat.pow_mul]
  exact (L.ordinary_size hs hn hz).presentation_measure hz

include hs in
theorem ordinary_visible {H : Type} [Group H] (μ : M.G →* H)
    (hl : μ.ker ≤ M.action.left.ker) : Visible μ L.ordinaryTable where
  fixed := hl.trans w.rows_kernel
  stable := by
    intro (u : w.Row) (v : w.Row) b hb
    change L.ordinaryEntry u v = some b at hb
    have he := L.ordinary_exact u v
    rw [entries,hb] at he
    change RightSet (listGroup b.generators) b.rep = _ at he
    have hit := mem_rightSet_self (listGroup b.generators) b.rep
    rw [he] at hit
    intro g hg
    rw [← mul_mem_rightSet g b.rep,he]
    exact w.entry_kernel (hl hg) ((w.linear_silent hs).2 g (hl hg)) hit

end Service

variable [method : Policy d] (w : x.Seed)
    (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

theorem selected_measure (hz : M.Bounds n) :
    (w.selectedTable hs hn).measure (Homogeneous.Relative.presentation M) ≤
      fullTableSize.eval (Scales.mk d).P n := by
  change _ ≤ (Scales.mk d).P ^ 0 * n ^ (12*14)
  rw [pow_zero,one_mul,Nat.pow_mul]
  exact (w.selected_small hs hn hz).presentation_measure hz

theorem selected_visible {H : Type} [Group H] (μ : M.G →* H)
    (hl : μ.ker ≤ M.action.left.ker) : Visible μ (w.selectedTable hs hn) := by
  unfold selectedTable
  cases method.charts with
  | none => exact (Nonprincipal.Rows.build w hs hn).visible μ hl hs
  | some C => exact (C.service w hs hn).ordinary_visible hs μ hl

end GI.Vector.Affine.Job.Seed
