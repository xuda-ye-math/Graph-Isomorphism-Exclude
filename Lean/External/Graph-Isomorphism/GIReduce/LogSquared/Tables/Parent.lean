module

public import GIReduce.LogSquared.Tables.Cosets

@[expose] public section

/-!
# Parent maps and the leaf projection

The last subgroup need only be contained in a point stabilizer.
No assumption puts that stabilizer on the chain itself.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]

namespace Node

variable (D : Listing T) (S U : Node T) (ν : G →* T)

variable {n : ℕ} (σ : RightAction G (Fin n)) (r : T → Fin n)
    (hr : ∀ x y, x*y⁻¹ ∈ S.group → r x = r y)
    (ho : Function.Surjective r) (hm : ∀ x g, r (x*ν g) = σ.act (r x) g)

def descend (i : Fin (S.points D).length) :=
  Quotient.liftOn' ((S.number D).symm i) (fun x => r x⁻¹) fun x y h =>
    hr _ _ (by rw [inv_inv]; exact (QuotientGroup.leftRel_apply.mp h))

theorem descend_point (x : T) : S.descend D r hr (S.point D x) = r x := by
  rw [descend,point,Equiv.symm_apply_apply]
  exact congrArg r (inv_inv x)

def project : Layer (S.action D ν) σ where
  parent := S.descend D r hr
  covers j := by
    obtain ⟨x,rfl⟩ := ho j
    exact ⟨S.point D x,S.descend_point D r hr x⟩
  respects i g := by
    obtain ⟨x,rfl⟩ := S.onto D i
    rw [S.move,S.descend_point,S.descend_point,hm]

variable (h : S.group ≤ U.group)

def above : Layer (S.action D ν) (U.action D ν) :=
  S.project D ν _ (U.point D) (fun x y hx => (U.point_eq D x y).mpr (h hx))
    (U.onto D) (fun x g => (U.move D ν x g).symm)

theorem above_point (x : T) :
    (S.above D U ν h).parent (S.point D x) = U.point D x :=
  S.descend_point D (U.point D) (fun a b hx => (U.point_eq D a b).mpr (h hx)) x

theorem decreases [Finite T] (hs : S.group < U.group) :
    (U.points D).length < (S.points D).length := by
  rw [count,count,← Subgroup.relIndex_mul_index hs.le]
  have he : S.group.relIndex U.group ≠ 1 :=
    fun h => hs.not_ge (Subgroup.relIndex_eq_one.mp h)
  have hp : 0 < S.group.index := Subgroup.index_pos
  rw [← Subgroup.relIndex_mul_index hs.le] at hp
  have hn := (Nat.mul_pos_iff_of_pos_right (show 0 < U.group.index from Subgroup.index_pos)).mp hp
  have hx := Nat.mul_le_mul_right U.group.index
    (show 2 ≤ S.group.relIndex U.group by omega)
  have : 0 < U.group.index := Subgroup.index_pos
  omega

end Node
end GI.LogSquared.Star
