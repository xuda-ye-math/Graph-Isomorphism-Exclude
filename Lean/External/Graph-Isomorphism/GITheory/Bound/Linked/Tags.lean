module

public import GITheory.Bound.Linked.Control
public import GITheory.Bound.Intersection.Wreath

@[expose] public section

/-!
# Enlarging the top by a single root action

Even after refining the list of homogeneous generators, the order
bound uses the original top and the original controls at the root.
It does not charge the full symmetric group on the fiber.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X Y : Type*} [Group G] [Group Q] (S : System G Q I X) (i : I)
    [DecidablePred (· ∈ S.fiber i)] (H : Subgroup (S.isotropy i))

def inclusion := (S.isotropy i).subtype.comp H.subtype

def tags := (S.top.comp (S.inclusion i H)).prod
  ((S.focused i).toPerm.rangeRestrict.comp H.subtype)

abbrev Tags := (S.tags i H).range

def forgetRoot := (MonoidHom.fst _ _).comp (S.Tags i H).subtype

theorem tags_class {d : ℕ} [Finite Q] [Finite X] (hq : GammaHat d Q)
    (hp : GammaHat d S.points.toPerm.range) :
    GammaHat d (S.Tags i H) :=
  GammaHat.of_injective (S.Tags i H).subtype (Subgroup.subtype_injective _)
    (Wreath.product_class hq (S.focused_class i hp))

theorem tags_ker (g : H) :
    (S.tags i H).rangeRestrict g = 1 ↔ S.top g.val.val = 1 ∧
      ∀ x ∈ S.fiber i, S.points.act x g.val.val = x := by
  rw [← S.focused_ker i g.val,MonoidHom.mem_ker]
  exact ⟨fun h => ⟨congrArg (fun q => q.val.1) h,congrArg (fun q => q.val.2.val) h⟩,
    fun h => Subtype.ext (Prod.ext h.1 (Subtype.ext h.2))⟩

variable [Finite Q] [Finite X] [Finite Y]

theorem Controls.tags_card (u : Y → X) (h : S.Controls i u) :
    Nat.card (S.Tags i H) ≤ Nat.card Q * (Nat.card X)^(Nat.card Y) := by
  let f := S.tags i H
  let g := Function.surjInv f.rangeRestrict_surjective
  have hg (a : f.range) : f.rangeRestrict (g a) = a :=
    Function.rightInverse_surjInv f.rangeRestrict_surjective a
  let code : f.range → Q × (Y → X) :=
    fun a => (S.top (g a).val.val,fun y => S.points.act (u y) (g a).val.val)
  have inj : Function.Injective code := by
    intro a b he
    have ht : S.top (g a).val.val = S.top (g b).val.val := congrArg Prod.fst he
    have H : f.rangeRestrict (g a) = f.rangeRestrict (g b) :=
      Subtype.ext (Prod.ext ht (Subtype.ext (h.equal S i u (g a).val (g b).val ht
        (congrFun (congrArg Prod.snd he)))))
    exact (hg a).symm.trans (H.trans (hg b))
  simpa only [Nat.card_prod,Nat.card_fun] using Nat.card_le_card_of_injective code inj

theorem Controls.tags_log (u : Y → X) (h : S.Controls i u) :
    Nat.clog 2 (Nat.card (S.Tags i H)) ≤
      Nat.clog 2 (Nat.card Q) + Nat.card Y * Nat.clog 2 (Nat.card X) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Nat.mul_comm (Nat.card Y),pow_mul]
  exact (h.tags_card S i H u).trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

end GI.Faithful.Linked.System
