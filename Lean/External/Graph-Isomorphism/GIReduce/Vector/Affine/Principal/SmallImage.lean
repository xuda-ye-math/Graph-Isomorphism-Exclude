module

public import GIReduce.Vector.Affine.Search.Visible

@[expose] public section

/-!
# Small images without enumerating the ambient group

Enumerate the regular orbit from image generators, with a supplied
upper bound on image size. This also computes the full kernel.
-/

namespace GI.Vector.Affine.SmallImage

open GI.Service

variable {G L P : Type} [Group G] [Group L] [Finite G] [DecidableEq L]
    (q : G →* L) (s : List G) (hs : listGroup s = ⊤)
    (m : ℕ) (hm : Nat.card q.range ≤ m)

def regular : RightAction G q.range where
  act x g := x * q.rangeRestrict g
  act_one x := by rw [map_one,mul_one]
  act_mul x g h := by rw [map_mul,mul_assoc]

def images := (Sift.stages (regular q) 1 s m).map ((regular q).act 1)

include hs hm

theorem full (x : q.range) : x ∈ images q s m := by
  have hr : Finite q.range := Finite.of_surjective q.rangeRestrict q.rangeRestrict_surjective
  let _ := Fintype.ofFinite q.range
  obtain ⟨g,rfl⟩ := q.rangeRestrict_surjective x
  have he : (regular q).act 1 g = q.rangeRestrict g := one_mul _
  rw [← he,images,← List.mem_toFinset]
  by_contra hn
  have hl := Sift.strict_growth (regular q) 1 s (hs.ge (Subgroup.mem_top g)) m hn
  exact hl.not_ge ((Finset.card_le_univ _).trans (Nat.card_eq_fintype_card.symm.le.trans hm))

@[instance_reducible] def enumerate : Fintype q.range := Fintype.ofList (images q s m) (full q s hs m hm)

variable [DecidableEq G] [Fintype P] [DecidableEq P] (D : Domain G P)

def kernel : List G :=
  let _ := enumerate q s hs m hm
  D.reduce (Sift.stabilizerList (regular q) 1 s)

theorem kernel_eq : listGroup (kernel q s hs m hm D) = q.ker := by
  rw [kernel,D.reduce_eq,Sift.stabilizerList_correct,hs,top_inf_eq]
  ext g
  rw [RightAction.mem_stabilizer,MonoidHom.mem_ker]
  change (1 : q.range) * q.rangeRestrict g = 1 ↔ q g = 1
  rw [one_mul]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem kernel_short : (kernel q s hs m hm D).length ≤ Fintype.card P ^ 2 :=
  D.reduce_bound _

end GI.Vector.Affine.SmallImage
