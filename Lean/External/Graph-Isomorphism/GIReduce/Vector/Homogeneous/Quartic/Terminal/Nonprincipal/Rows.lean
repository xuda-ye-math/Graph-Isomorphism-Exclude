module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Orbit

@[expose] public section

/-!
# Visibility and measure of the direct table in a relative presentation

The ordinary and relative solvers share the same table and local
work bound. The relative solver also needs invariance under the
invisible kernel and a measure for its reduced presentation.
-/

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal

open GI.Faithful GI.Tables GI.Bound GI.Quartic
open GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Affine.Frame.{0,0} p P d} {x : Affine.Job M}

namespace Rows

variable {w : x.Seed} (s : Rows w)

theorem visible {L : Type} [Group L] (μ : M.G →* L) (hl : μ.ker ≤ M.action.left.ker)
    (hs : M.action.Simple) : Visible μ s.table where
  fixed := hl.trans w.rows_kernel
  stable := by
    intro (i : w.Row) (j : w.Row) b hb
    change s.entry i j = some b at hb
    have he := s.entry_exact i j
    rw [Tables.entries,hb] at he
    change RightSet (listGroup b.generators) b.rep = _ at he
    have hit := mem_rightSet_self (listGroup b.generators) b.rep
    rw [he] at hit
    intro g hg
    rw [← mul_mem_rightSet g b.rep,he]
    exact w.entry_kernel (hl hg) ((w.linear_silent hs).2 g (hl hg)) hit

theorem measure (hs : M.action.Simple) (hn : ¬ Affine.Principal M.action x.f)
    (hz : M.Bounds n) : s.table.measure (Relative.presentation M) ≤
      fullTableSize.eval (Scales.mk d).P n := by
  change _ ≤ (Scales.mk d).P ^ 0 * n ^ (12*14)
  rw [pow_zero,one_mul,Nat.pow_mul]
  refine Affine.Frame.SmallTable.presentation_measure ⟨(w.row_bound hs hn).trans hz.dimension,?_⟩ hz
  intro (i : w.Row) (j : w.Row) b hb
  change s.entry i j = some b at hb
  rw [s.entry_eq] at hb
  exact ((s.get (w.index.symm i)).cell (w.index.symm j)).short b hb

end Rows
end GI.Vector.Homogeneous.Terminal.Nonprincipal
