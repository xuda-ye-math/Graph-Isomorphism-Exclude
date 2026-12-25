module

public import GITheory.Group.Height.Maximal
public import GITheory.Group.Semisimple.Orders
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# A two-layer normal subgroup of large order

The centralizer of the normal subgroup is contained in it. The
automorphism group is bounded using only a logarithmic generating set.
No classification theorem is involved.
-/

namespace GI.Height

universe u

open Subgroup

variable {G : Type u} [Group G] [Finite G]

theorem volume.aut (G : Type u) [Group G] [Finite G] :
    volume (MulAut G) ≤ 4 * volume G ^ 2 := by
  have h := Simple.aut_square (bounds G).2
  rw [mul_pow] at h
  exact (le_log _).trans ((Nat.log_mono_right h).trans (Nat.log_pow (by decide : 1 < 2) _).le)

theorem volume.self_centralizing (K : Subgroup G) [K.Normal]
    (hc : centralizer (K : Set G) ≤ K) : volume G ≤ 5 * volume K ^ 2 := by
  let f := Simple.conjugation (MulEquiv.refl K)
  have hk : f.ker ≤ K := (Simple.conjugation_kernel (MulEquiv.refl K)).le.trans hc
  have hb := injective (inclusion hk) (inclusion_injective hk)
  have hr := (mono f.range).trans (aut K)
  have hp := Nat.le_self_pow (by decide : 2 ≠ 0) (volume K)
  rw [kernel f]
  omega

structure Large (K : Subgroup G) : Prop where
  normal : K.Normal
  layer : CentralLayer K
  centralizer_le : centralizer (K : Set G) ≤ K

namespace Large

variable {K : Subgroup G}

theorem exists_large (G : Type u) [Group G] [Finite G] : ∃ K : Subgroup G, Large K := by
  obtain ⟨K,hn,hk,hc⟩ := CentralLayer.exists_large G
  exact ⟨K,hn,hk,hc⟩

theorem size (h : Large K) : volume G ≤ 5 * volume K ^ 2 := by
  have := h.normal
  exact volume.self_centralizing K h.centralizer_le

theorem positive [Nontrivial G] (h : Large K) : 0 < volume K := by
  by_contra! he
  have hu := h.size
  rw [Nat.eq_zero_of_le_zero he] at hu
  exact (volume.pos G).not_ge hu

omit [Finite G]

def central (K : Subgroup G) := K ⊓ centralizer (K : Set G)

instance [K.Normal] : (central K).Normal := by unfold central; infer_instance

theorem central_commutative (K : Subgroup G) : IsMulCommutative (central K) :=
  isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (mem_centralizer_iff.mp y.property.2 _ x.property.1)

theorem image (h : Large K) [K.Normal] :
    Layer (K.map (QuotientGroup.mk' (central K))) :=
  h.layer.center_image _ (QuotientGroup.ker_mk' (central K))

end Large
end GI.Height


