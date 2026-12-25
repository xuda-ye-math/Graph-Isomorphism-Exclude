module

public import GIReduce.Bound.LogSquared.Marks.Goal

@[expose] public section

/-!
# The kernel is preserved separately on each row

A global kernel identity alone does not suffice for independent
row actions. Restrict the argument to one fiber at a time.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open Function
variable {F} (x : F.RowSource)

theorem cut_apply (r : x.Row b) (g : x.S) (p : Point F b) (h : x.rowOf b p.val.1 = r) :
    (projection b x).cut r g (index F b p) = index F b (restrict F b g.val.val p) :=
  ((projection b x).cut_inside r g ((owner_number b x p).trans h)).trans
    (point_apply b x g.val p)

theorem cut_other (r : x.Row b) (g : x.S) (p : Point F b) (h : x.rowOf b p.val.1 ≠ r) :
    (projection b x).cut r g (index F b p) = index F b p :=
  (projection b x).cut_outside r g (fun he => h ((owner_number b x p).symm.trans he))

theorem cut_iff (r : x.Row b) (g : x.S) : (projection b x).cut r g = 1 ↔
    ∀ p : Point F b, x.rowOf b p.val.1 = r → restrict F b g.val.val p = p := by
  constructor
  · intro hg p hp
    apply (index F b).injective
    rw [← cut_apply b x r g p hp,hg,Equiv.Perm.one_apply]
  intro h
  apply Equiv.ext
  intro i
  obtain ⟨p,rfl⟩ := (index F b).surjective i
  by_cases hp : x.rowOf b p.val.1 = r
  · rw [cut_apply b x r g p hp,h p hp,Equiv.Perm.one_apply]
  exact cut_other b x r g p hp


theorem same_cut (r : x.Row b) (g : x.S) :
    (projection b x).cut r g = 1 ↔ (x.projection b).cut r g = 1 := by
  rw [cut_iff,x.cut_iff]
  constructor
  · intro h p hp
    have hf : F.FixedAt b g.val.val p.1 := by
      apply F.fixedAt_of_read
      intro v _
      apply coordinate F b p.1 g.val.val _ v
      intro q hq he
      exact congrArg Subtype.val (h ⟨q,hq⟩ (he.symm ▸ hp : x.rowOf b q.1 = r))
    exact hf p.2
  exact fun h p hp => Subtype.ext (h p.val hp)

theorem cut_kernel (r : x.Row b) :
    ((projection b x).cut r).ker = ((x.projection b).cut r).ker := by
  ext g
  exact same_cut b x r g

end GI.LogSquared.Marks
end
