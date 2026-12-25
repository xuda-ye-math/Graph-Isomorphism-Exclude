module

public import GIReduce.LogSquared.Tables.Tower
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Numbering a chain of right cosets

The right coset Hx is stored as the ordinary left coset of the
inverse of x. Number a quotient by taking its list in the order
induced by the given group table, with duplicates removed.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]

structure Listing (T : Type) where
  elements : List T
  all (x : T) : x ∈ elements

structure Node (T : Type) [Group T] where
  group : Subgroup T
  test : DecidablePred (· ∈ group)

namespace Node

variable (D : Listing T) (S : Node T)

def points : List (T ⧸ S.group) :=
  letI := S.test
  (D.elements.map (QuotientGroup.mk (s := S.group))).dedup

theorem covers (x : T ⧸ S.group) : x ∈ S.points D := by
  let := S.test
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨y,D.all y,rfl⟩)

def number : (T ⧸ S.group) ≃ Fin (S.points D).length :=
  letI := S.test
  { toFun := fun x => ⟨_,List.idxOf_lt_length_of_mem (S.covers D x)⟩
    invFun := (S.points D).get
    left_inv := fun _ => List.idxOf_get _
    right_inv := fun i => Fin.ext (List.get_idxOf (List.nodup_dedup _) i) }

theorem count : (S.points D).length = S.group.index := by
  rw [Subgroup.index_eq_card,Nat.card_congr (S.number D),Nat.card_fin]

def point (x : T) := S.number D (QuotientGroup.mk x⁻¹)

theorem onto : Function.Surjective (S.point D) := by
  intro i
  obtain ⟨x,hx⟩ := (S.number D).surjective i
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨y⁻¹,by rw [point,inv_inv,hx]⟩

theorem point_eq (x y : T) : S.point D x = S.point D y ↔ x*y⁻¹ ∈ S.group := by
  rw [point,point,Equiv.apply_eq_iff_eq,QuotientGroup.eq,inv_inv]

variable (ν : G →* T)

def action : RightAction G (Fin (S.points D).length) where
  act i g := S.number D ((ν g)⁻¹ • (S.number D).symm i)
  act_one i := by rw [map_one,inv_one,one_smul,Equiv.apply_symm_apply]
  act_mul i g h := by rw [map_mul,mul_inv_rev,mul_smul,Equiv.symm_apply_apply]

theorem move (x : T) (g : G) :
    (S.action D ν).act (S.point D x) g = S.point D (x*ν g) := by
  simp only [point,action,Equiv.symm_apply_apply,mul_inv_rev]
  rfl

theorem fixes : ν.ker ≤ (S.action D ν).toPerm.ker := by
  intro g hg
  apply ((S.action D ν).ker_iff_fixed _).mpr
  intro i
  obtain ⟨x,rfl⟩ := S.onto D i
  rw [move,MonoidHom.mem_ker.mp hg,mul_one]

end Node
end GI.LogSquared.Star
