module

public import GITheory.Bound.Linked.Focus
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Bounding entry image order by controlling points

Only the top and the images of listed points are counted. The
point list may depend on the source row and is not used by the
algorithm. In particular the list can be a diagonal of a square.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X Y : Type*} [Group G] [Group Q] (S : System G Q I X) (i : I)
    (u : Y → X)

def Controls : Prop :=
  ∀ g : S.isotropy i, S.top g.val = 1 →
    (∀ y, S.points.act (u y) g.val = u y) →
      ∀ x ∈ S.fiber i, S.points.act x g.val = x

variable [DecidablePred (· ∈ S.fiber i)]

theorem Controls.equal (h : S.Controls i u) (g k : S.isotropy i)
    (ht : S.top g.val = S.top k.val)
    (he : ∀ y, S.points.act (u y) g.val = S.points.act (u y) k.val) :
    (S.focused i).toPerm g = (S.focused i).toPerm k := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,S.focused_ker]
  apply h
  · rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,ht,mul_inv_cancel]
  intro y
  rw [Subgroup.coe_mul,Subgroup.coe_inv,S.points.act_mul,he,S.points.act_inv]

variable [Finite Q] [Finite X] [Finite Y]

theorem Controls.card (h : S.Controls i u) :
    Nat.card (S.focused i).toPerm.range ≤ Nat.card Q * (Nat.card X)^(Nat.card Y) := by
  let f := (S.focused i).toPerm
  let g := Function.surjInv f.rangeRestrict_surjective
  have hg (a : f.range) : f.rangeRestrict (g a) = a :=
    Function.rightInverse_surjInv f.rangeRestrict_surjective a
  let code : f.range → Q × (Y → X) :=
    fun a => (S.top (g a).val,fun y => S.points.act (u y) (g a).val)
  have inj : Function.Injective code := by
    intro a b he
    have H : f.rangeRestrict (g a) = f.rangeRestrict (g b) :=
      Subtype.ext (h.equal S i u (g a) (g b) (congrArg Prod.fst he)
        (congrFun (congrArg Prod.snd he)))
    exact (hg a).symm.trans (H.trans (hg b))
  simpa only [Nat.card_prod,Nat.card_fun] using Nat.card_le_card_of_injective code inj

theorem Controls.log (h : S.Controls i u) :
    Nat.clog 2 (Nat.card (S.focused i).toPerm.range) ≤
      Nat.clog 2 (Nat.card Q) + Nat.card Y * Nat.clog 2 (Nat.card X) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Nat.mul_comm (Nat.card Y),pow_mul]
  exact (h.card S i u).trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

end GI.Faithful.Linked.System
