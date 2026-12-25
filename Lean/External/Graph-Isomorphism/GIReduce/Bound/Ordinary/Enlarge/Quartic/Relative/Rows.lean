module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Tables
public import GIReduce.Bound.Ordinary.TopPrincipal.Batch

@[expose] public section

/-!
# The invisible subgroup through a composite restriction

The subgroup of a restriction contains the entire linear kernel.
Normality then fixes each coset. Equivariance of the projection
preserves the kernel on the restricted vectors and implies that
every correct ambient entry is a union of full fibers.
-/

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.FiniteAlgebra GI.Faithful

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    (i : Subframe N μ M) (C : M.Restriction)

def child : Subframe N μ C.child where
  into := i.into.comp C.embed
  inj := i.inj.comp C.faithful
  reads := by
    intro g a
    rw [MonoidHom.comp_apply,i.reads,← RightAction.inv_toPerm_apply,
      ← RightAction.inv_toPerm_apply,C.compatible]
  full := by
    intro g hg
    obtain ⟨a,rfl⟩ := i.full hg
    obtain ⟨b,rfl⟩ := C.kernel (i.fixed (show a ∈ (μ.comp i.into).ker from hg))
    exact ⟨b,rfl⟩
  fixed g hg := C.kernel_inside g (i.fixed hg)

variable [DecidableEq P]

theorem row_fixed : (μ.comp i.into).ker ≤ C.outer.toPerm.ker := by
  intro g hg
  apply (C.outer.ker_iff_fixed g).mpr
  intro a
  apply (C.outer_iff _ _ g).mpr
  apply C.kernel
  exact (inferInstance : M.action.left.ker.Normal).conj_mem
    g (i.fixed hg) (C.rep a)

theorem row_stable (v u : M.V) (A : C.Grid) (ha : C.GoodGrid v u A)
    (a b : C.Row) (z : GeneratorCoset M.G) (hz : C.entries A a b = some z) :
    (μ.comp i.into).ker ≤ listGroup z.generators := by
  have he := congrFun (congrFun (C.exact_entries v u A ha) a) b
  rw [Tables.entries,hz] at he
  change RightSet (listGroup z.generators) z.rep = _ at he
  have hit := mem_rightSet_self (listGroup z.generators) z.rep
  rw [he] at hit
  intro g hg
  rw [← mul_mem_rightSet g z.rep,he]
  have hf := (C.outer.ker_iff_fixed g).mp (row_fixed i C hg) a
  have hm := (M.action.left_eq_one g).mp (i.fixed hg) v
  constructor
  · rw [C.outer.act_mul,hf]
    exact hit.1
  rw [← C.row_act,M.action.act_mul,hm,C.outer.act_mul,hf,C.row_act]
  exact hit.2

end GI.Vector.Homogeneous.Terminal.Principal
