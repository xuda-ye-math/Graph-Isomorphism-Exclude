module

public import GITheory.Vector.Homogeneous.Split.Table
public import GITheory.Vector.Homogeneous.Split.Carry
public import GITheory.Abelian.Types.RowsMoves

@[expose] public section

/-!
# The synchronized rows for a homogeneous split

The new top is any concrete presentation of the quotient by the
common kernel. Its action on blocks is determined by lifts. Each
synchronized row uses the actual image of the common kernel.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) {Q P : Type} [Group Q] [Group P] (p : Types.Projection K Q)
  (q : Types.Projection S.core P) (x y : V)

theorem factor (i : I) (g k : G) (he : q.π g = q.π k) :
    S.τ.act i g = S.τ.act i k := by
  have hh : g*k⁻¹ ∈ S.core := (q.maps_one _).mp (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have h := congrArg (fun b => S.τ.act b k) (S.core_fixed i hh)
  rwa [← RightAction.act_mul,inv_mul_cancel_right] at h

def labels : RightAction P I where
  act a v := S.τ.act a (q.lift v)
  act_one a := S.core_fixed a ((q.maps_one _).mp (q.right_inv _))
  act_mul a v w := by
    rw [← RightAction.act_mul]
    exact S.factor q a _ _ (by rw [map_mul,q.right_inv,q.right_inv,q.right_inv])

theorem labels_apply (i : I) (g : G) :
    (S.labels q).act i (q.π g) = S.τ.act i g :=
  S.factor q i _ _ (q.right_inv _)

theorem labels_transitive (D : Model ρ K) : (S.labels q).Transitive := by
  intro i j
  obtain ⟨k,hk⟩ := D.transitive S i j
  exact ⟨_,(S.labels_apply q i k.val).trans hk⟩

def rows : q.Rows I where
  action := S.labels q
  table := S.table x y
  compatible := {
    moves := fun i _ g h => (S.labels_apply q i g).trans h.1
    ternary := (S.compatible x y).ternary }

theorem rows_apply (i : I) (g : G) :
    (S.rows q x y).action.act i (q.π g) = S.τ.act i g := S.labels_apply q i g

theorem invisible (i : I) (u : S.core) (g : G) (h : S.project p i u = 1) (j : I) :
    u.val*g ∈ S.table x y i j ↔ g ∈ S.table x y i j := by
  change _ ∧ _ ↔ _ ∧ _
  rw [RightAction.act_mul,S.core_fixed i u.property,ρ.act_mul,
    (S.project_fix p i u).mp h (S.cut i x) (S.column i x).property]

variable [K.Normal]

def factors : (S.rows q x y).Factors (fun i => ↥(S.R p i)) where
  project i := (S.project p i).rangeRestrict
  onto i := (S.project p i).rangeRestrict_surjective
  silent i u g h := S.invisible p x y i u g (congrArg Subtype.val (MonoidHom.mem_ker.mp h)) _
  move i g u := by
    have he (a : I) (v : S.core) :
        v ∈ (S.project p a).rangeRestrict.ker ↔ S.project p a v = 1 :=
      ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),fun h => Subtype.ext h⟩
    rw [he,he,S.rows_apply]
    obtain ⟨e,ht⟩ := S.transport p (show S.τ.act i g = _ from rfl)
    rw [ht,map_eq_one_iff e e.injective]

end System
end GI.Vector.Homogeneous.Split
