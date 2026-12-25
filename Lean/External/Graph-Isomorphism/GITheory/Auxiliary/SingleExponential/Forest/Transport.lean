module

public import GITheory.Auxiliary.SingleExponential.Forest.Cocycle

@[expose] public section

/-!
# Local transitions in transported coordinates

Choose transports to the vertices in an orbit. A product of transitions
cancels the transport to the intermediate vertex. On a stabilizer a
transition is conjugate to the actual local permutation.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {u : Finset X}

def shift (H : Subgroup (Perm X)) (u : Finset X) : H →* Perm (orbit H u) :=
  induced H.subtype _ (fun g _ => stable_orbit g.property)

structure Routes (H : Subgroup (Perm X)) (u : Finset X) where
  pick : orbit H u → H
  picked : ∀ v, regions X (pick v).val u = v.val

namespace Routes

def some (H : Subgroup (Perm X)) (u : Finset X) : Routes H u where
  pick v := ⟨(mem_orbit.mp v.property).choose,(mem_orbit.mp v.property).choose_spec.1⟩
  picked v := (mem_orbit.mp v.property).choose_spec.2

variable (d : Routes H u)

def turn (g : H) (v : orbit H u) : H := (d.pick (shift H u g v))⁻¹ * g * d.pick v

theorem turn_fixed (g : H) (v : orbit H u) : Stable (d.turn g v).val u := by
  apply move_eq.mp
  let w := shift H u g v
  change regions X ((d.pick w).val⁻¹ * g.val * (d.pick v).val) u = u
  rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,d.picked,Perm.inv_def]
  exact (regions X (d.pick w).val).symm_apply_eq.mpr (d.picked w).symm

def spin (ha : H ≤ T.aut) (g : H) (v : orbit H u) : T.image H u :=
  let k : scope u (T.children u) :=
    ⟨(d.turn g v).val,T.in_scope (ha (d.turn g v).property) (d.turn_fixed g v)⟩
  ⟨observe _ _ k,k,(d.turn g v).property,rfl⟩

theorem spin_mul (ha : H ≤ T.aut) (g k : H) (v : orbit H u) :
    d.spin ha (g*k) v = d.spin ha g (shift H u k v) * d.spin ha k v := by
  have he : d.turn (g*k) v = d.turn g (shift H u k v) * d.turn k v := by
    unfold turn
    rw [map_mul,Perm.mul_apply]
    group
  apply Subtype.ext
  ext w : 1
  apply Subtype.ext
  change regions X (d.turn (g*k) v).val w.val = regions X (d.turn g (shift H u k v)).val
    (regions X (d.turn k v).val w.val)
  rw [he,Subgroup.coe_mul,map_mul,Perm.mul_apply]

theorem spin_stable (ha : H ≤ T.aut) (g : H) (v : orbit H u)
    (hs : Stable g.val v.val) :
    (carryChildren (ha (d.pick v).property) (d.picked v)).permCongr (d.spin ha g v).val =
      observe _ _ ⟨g.val,T.in_scope (ha g.property) hs⟩ := by
  have he : shift H u g v = v := Subtype.ext (move_eq.mpr hs)
  have ht : (d.pick v).val * (d.turn g v).val * (d.pick v).val⁻¹ = g.val := by
    unfold turn
    rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  ext w : 1
  rw [permCongr_apply]
  apply Subtype.ext
  change regions X (d.pick v).val (regions X (d.turn g v).val (regions X (d.pick v).val⁻¹ w.val)) =
    regions X g.val w.val
  exact Eq.trans (by rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply])
    (congrArg (fun k => regions X k w.val) ht)

theorem transitions (ha : H ≤ T.aut) {A : Type*} [Group A] [Finite A]
    (φ : T.image H u →* A) :
    ∃ K ≤ H, K.relIndex H ≤ Nat.card A ^ (orbit H u).card ∧
      (∀ g : H, g.val ∈ K ↔ ∀ v, φ (d.spin ha g v) = 1) ∧
      ∀ v : orbit H u, ∀ k ∈ T.image K v.val, ∃ j : T.image H u, φ j = 1 ∧
        (carryChildren (ha (d.pick v).property) (d.picked v)).permCongr j.val = k := by
  obtain ⟨K,hK,hc,hg⟩ := preserve H (shift H u) (fun g v => φ (d.spin ha g v))
    (by intro g k i; rw [d.spin_mul,map_mul])
  rw [Fintype.card_coe] at hc
  refine ⟨K,hK,hc,hg,?_⟩
  rintro v _ ⟨k,hk,rfl⟩
  let g : H := ⟨k.val,hK hk⟩
  exact ⟨d.spin ha g v,(hg g).mp hk v,d.spin_stable ha g v (mem_scope.mp k.property).1⟩

end Routes
end GI.Auxiliary.SingleExponential.Forest.Tree
