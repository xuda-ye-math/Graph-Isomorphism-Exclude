module

public import GIReduce.Vector.Affine.Principal.LayerMap

@[expose] public section

/-! # Numbering the computed regular action of a small image -/

namespace GI.Vector.Affine.SmallImage

open Equiv

variable {G L : Type} [Group G] [Group L] [Finite G] [DecidableEq L]
    (q : G →* L) (s : List G) (hs : listGroup s = ⊤)
    (m : ℕ) (hm : Nat.card q.range ≤ m)

def number (hs : listGroup s = ⊤) (hm : Nat.card q.range ≤ m) :
    q.range ≃ Fin (images q s m).length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (full q s hs m hm x)⟩
  invFun := (images q s m).get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (Sift.stages_nodup (regular q) 1 s m) i)

def presentation (hs : listGroup s = ⊤) (hm : Nat.card q.range ≤ m) :
    G →* Perm (Fin (images q s m).length) :=
  (number q s m hs hm).permCongrHom.toMonoidHom.comp (regular q).toPerm

include hs hm

theorem length : (images q s m).length = Nat.card q.range := by
  rw [Nat.card_congr (number q s m hs hm),Nat.card_fin]

theorem presentation_ker : (presentation q s m hs hm).ker = q.ker := by
  rw [presentation,MonoidHom.ker_comp_of_injective _ _
    (number q s m hs hm).permCongrHom.injective]
  ext g
  rw [← Subgroup.inv_mem_iff,MonoidHom.mem_ker,map_inv,inv_eq_one,MonoidHom.mem_ker]
  constructor
  · intro h
    have he := DFunLike.congr_fun h (1 : q.range)
    rw [RightAction.toPerm_apply] at he
    change (1 : q.range) * q.rangeRestrict g⁻¹ = 1 at he
    rw [one_mul,map_inv,inv_eq_one] at he
    exact congrArg Subtype.val he
  · intro h
    apply Equiv.ext
    intro x
    change x * q.rangeRestrict g⁻¹ = x
    rw [map_inv,show q.rangeRestrict g = 1 from Subtype.ext h,inv_one,mul_one]

end GI.Vector.Affine.SmallImage
