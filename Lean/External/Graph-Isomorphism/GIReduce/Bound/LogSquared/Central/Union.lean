module

public import GIReduce.Bound.LogSquared.Central.Conjugates

@[expose] public section

/-!
# A single roster for all the projective representatives

Each row is an actual linear image of a layer element. Coincident
images are kept only once. The union is closed under the entire
acting group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra Subgroup Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)
open GI.Vector.Affine GI.Tables GI.Tables.Fixed GI.Sift
variable [Finite G] [Finite V] (J : Subgroup G) [J.Normal]
    [DecidableEq (V ≃ₗ[F] V)] (s : List G) (m : ℕ)
variable [DecidableEq (ρ.operators ≃ₗ[F] ρ.operators)] (l : List J)
    (he : IsField (ρ.intertwiners ⊤)) (hs : listGroup s = ⊤) (hl : listGroup l = ⊤)
    (hm : Nat.card (ρ.projected J).range ≤ m)

def points := ((representatives ρ J l m).flatMap (images ρ J s m)).dedup

include he hs hm in
theorem member (y : ρ.left.range) :
    y ∈ points ρ J s m l ↔ ∃ u ∈ representatives ρ J l m,
      ∃ g, (moves ρ).act (ρ.left.rangeRestrict u.val) g = y := by
  simp only [points,List.mem_dedup,List.mem_flatMap,images_iff ρ J s m he hs hm]

def roster : Roster (moves ρ) where
  points := points ρ J s m l
  distinct := List.nodup_dedup _
  closed := by
    intro y hy g
    rw [member ρ J s m l he hs hm] at hy ⊢
    obtain ⟨u,hu,k,rfl⟩ := hy
    exact ⟨u,hu,k*g,RightAction.act_mul _ _ _ _⟩

include he hl hm in
theorem point_bound : (points ρ J s m l).length ≤ m^3 := by
  have h (r : List J) : (r.flatMap (images ρ J s m)).length ≤ r.length * m^2 := by
    induction r with
    | nil => simp
    | cons x r ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (images_length ρ J s m he hm x)
  exact (List.dedup_sublist _).length_le.trans ((h _).trans
    ((Nat.mul_le_mul_right _ (length ρ J l m hl hm)).trans_eq (pow_succ' m 2).symm))

theorem full (u : J) (hu : u ∈ representatives ρ J l m) :
    ρ.left.rangeRestrict u.val ∈ (roster ρ J s m l he hs hm).points :=
  (member ρ J s m l he hs hm _).mpr ⟨u,hu,1,RightAction.act_one _ _⟩

theorem inside (y : ρ.left.range) (hy : y ∈ (roster ρ J s m l he hs hm).points) :
    y ∈ J.map ρ.left.rangeRestrict := by
  obtain ⟨u,_,g,rfl⟩ := (member ρ J s m l he hs hm _).mp hy
  have hu := (inferInstance : J.Normal).conj_mem _ u.property g⁻¹
  rw [inv_inv] at hu
  exact ⟨_,hu,by rw [map_mul,map_mul,map_inv]; rfl⟩

end GI.LogSquared.Central
