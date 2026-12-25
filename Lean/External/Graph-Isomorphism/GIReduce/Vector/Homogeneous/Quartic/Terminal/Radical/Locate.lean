module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Criterion
public import GIReduce.Vector.Homogeneous.Quartic.System.Centralizer

@[expose] public section

/-!
# Finding a seed and centralizing its normal closure

The quotient atom is found in an arbitrary normal interval of the
permutation cover. When its normal closure is a visible perfect
factor, its conjugacy orbit provides an explicit relative centralizer.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Service GI.ChiefStep GI.Vector.Affine.Search Subgroup
open GI.Vector.Homogeneous.Split.Atoms

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B H : Node G (Fintype.card X))

def locate (h : B.group < H.group) :
    {a : G // a ∈ H.group ∧ SimpleAt (QuotientGroup.mk' B.group a)} := by
  have := B.section_nontrivial H h
  let q := QuotientGroup.mk' B.group
  let l := fullList H.group H.gens H.generated
  let t := GI.Service.liftList H.group B.gens (B.generated.le.trans h.le)
  have ht : listGroup t = (q.subgroupMap H.group).ker := by
    unfold t q
    rw [liftList_eq,B.generated,ker_subgroupMap,QuotientGroup.ker_mk']
  let a := (D.restrict H.group).atom l (fullList_eq _ _ _) (q.subgroupMap H.group)
    (q.subgroupMap_surjective _) t ht
  exact ⟨a.val.val,a.val.property,a.property.up (section_normal (B := B.group)
    (U := H.group)).isSubnormal⟩

variable (a : G)

theorem grows :
    sectionGroup B.group (B.grow D s hs a).group = hull (QuotientGroup.mk' B.group a) := by
  let q := QuotientGroup.mk' B.group
  change (B.group ⊔ normalClosure {a}).map q = _
  have hb : B.group.map q = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' B.group).ge
  rw [Subgroup.map_sup,hb,bot_sup_eq,map_normalClosure _ _ (QuotientGroup.mk'_surjective B.group),
    Set.image_singleton]

variable {d : ℕ} (ha : SimpleAt (QuotientGroup.mk' B.group a))
    (hp : Group.IsPerfect (sectionGroup B.group (B.grow D s hs a).group))
    (hg : GammaHat d (sectionGroup B.group (B.grow D s hs a).group))

def shrink : Node G (Fintype.card X) := by
  let q := QuotientGroup.mk' B.group
  have ht : listGroup B.gens = q.ker := B.generated.trans (QuotientGroup.ker_mk' _).symm
  have h₁ : Group.IsPerfect (hull (q a)) := (grows D s hs B a) ▸ hp
  have h₂ : GammaHat d (hull (q a)) := (grows D s hs B a) ▸ hg
  exact {
    group := H.group ⊓ GI.ChiefStep.centralizer B.group (B.grow D s hs a).group
    normal := by
      rw [GI.ChiefStep.centralizer,grows,← kernel q (QuotientGroup.mk'_surjective B.group)]
      infer_instance
    gens := centralize D q (QuotientGroup.mk'_surjective _) s hs B.gens ht a ha h₁ h₂ H.gens
    generated := by
      rw [centralize_eq,H.generated,GI.ChiefStep.centralizer,grows]
    short := centralize_bound _ _ _ _ _ _ _ _ _ _ _ _ }

end GI.Vector.Homogeneous.Terminal.Radical
