module

public import GIReduce.Bound.Ordinary.Elementary.CellTable
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# Nonprincipal affine tables over a hidden cover

Conjugation by a member of the linear kernel fixes the chief section
pointwise. Hence it fixes every label on the factor orbit. If the
translation also vanishes, left multiplying a cell representative by
that element preserves both defining conditions of the cell.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful GI.FiniteAlgebra GI.Vector.Homogeneous.Terminal

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

theorem shift_kernel {g : N.G} (hg : g ∈ N.action.left.ker) : w.shift g = 1 := by
  apply MulEquiv.ext
  intro z
  obtain ⟨u,rfl⟩ := w.onto z
  rw [← w.move_project]
  change w.project (w.move g u) = w.project u
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,← w.kernel_eq,
    MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  apply Subtype.ext
  change N.action.left (MulAut.conjNormal g⁻¹ u).val = N.action.left u.val
  rw [MulAut.conjNormal_apply]
  simp only [map_mul,map_inv,MonoidHom.mem_ker.mp hg,
    inv_one,one_mul,mul_one]

theorem label_kernel {g : N.G} (hg : g ∈ N.action.left.ker) (i : w.Index) :
    w.labels.act i g = i := by
  apply w.injective
  rw [w.factor_act,w.shift_kernel hg]
  exact Subgroup.map_id _

variable [DecidableEq P]

theorem rows_kernel : N.action.left.ker ≤ w.rowAction.toPerm.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.Perm.ext
  intro i
  apply w.index.symm.injective
  rw [RightAction.toPerm_apply,w.rowAction_eq,w.label_kernel (N.action.left.ker.inv_mem hg)]
  rfl

theorem entry_kernel {g : N.G} (hg : g ∈ N.action.left.ker) (hf : x.f g = 0)
    {i j : w.Index} {b : N.G} (hb : b ∈ w.system.table x.target i j) :
    g*b ∈ w.system.table x.target i j := by
  constructor
  · change w.labels.act i (g*b) = j
    rw [w.labels.act_mul,w.label_kernel hg]
    exact hb.1
  · rw [x.cocycle,hf,map_zero,zero_add]
    exact hb.2

variable (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)

theorem full_stable (H : Subgroup N.G) (hl : H ≤ N.action.left.ker)
    (hf : ∀ g ∈ H, x.f g = 0) (i j : w.Row) (b : GeneratorCoset N.G)
    (hb : w.fullCell h hs hn i j = some b) : H ≤ listGroup b.generators := by
  have he := w.fullCell_exact h hs hn i j
  rw [Tables.entries,hb] at he
  change RightSet (listGroup b.generators) b.rep = _ at he
  have hit := mem_rightSet_self (listGroup b.generators) b.rep
  rw [he] at hit
  intro g hg
  rw [← mul_mem_rightSet g b.rep,he]
  exact w.entry_kernel (hl hg) (hf g hg) hit

theorem full_visible {L : Type} [Group L] (μ : N.G →* L)
    (hl : μ.ker ≤ N.action.left.ker) (hf : ∀ g ∈ μ.ker, x.f g = 0) :
    Visible μ (w.fullTable h hs hn) where
  fixed := hl.trans w.rows_kernel
  stable := w.full_stable h hs hn μ.ker hl hf

end GI.Vector.Affine.Job.Seed
