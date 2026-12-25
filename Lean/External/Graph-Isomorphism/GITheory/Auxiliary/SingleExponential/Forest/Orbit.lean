module

public import GITheory.Auxiliary.SingleExponential.Forest.Blocks

@[expose] public section

/-!
# Transporting local actions in a vertex orbit

Transporting the child labels conjugates the observed permutations.
Consequently activity, arity and oddness propagate to the entire orbit.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {g : Perm X} {u v : Finset X}

open scoped Classical in
noncomputable def orbit (H : Subgroup (Perm X)) (u : Finset X) :=
  Finset.univ.filter fun v => ∃ g ∈ H, regions X g u = v

theorem mem_orbit : v ∈ orbit H u ↔ ∃ g ∈ H, regions X g u = v := by simp [orbit]

theorem self_orbit (H : Subgroup (Perm X)) (u : Finset X) : u ∈ orbit H u :=
  mem_orbit.mpr ⟨1,H.one_mem,by simp⟩

theorem stable_orbit (hg : g ∈ H) (hv : v ∈ orbit H u) : regions X g v ∈ orbit H u := by
  obtain ⟨k,hk,rfl⟩ := mem_orbit.mp hv
  exact mem_orbit.mpr ⟨g*k,H.mul_mem hg hk,by rw [map_mul,Perm.mul_apply]⟩

def carryChildren (hg : g ∈ T.aut) (he : regions X g u = v) :
    T.children u ≃ T.children v where
  toFun w := ⟨regions X g w.val,he ▸ T.transport_child hg w.property⟩
  invFun w := ⟨regions X g⁻¹ w.val,by
    have := T.transport_child (T.aut.inv_mem hg) w.property
    have hv : regions X g⁻¹ v = u := by rw [← he,map_inv,Perm.inv_def,symm_apply_apply]
    rwa [hv] at this⟩
  left_inv w := Subtype.ext (by dsimp; rw [map_inv,Perm.inv_def,symm_apply_apply])
  right_inv w := Subtype.ext (by dsimp; rw [map_inv,Perm.inv_def,apply_symm_apply])

theorem arity_orbit (ha : H ≤ T.aut) (hv : v ∈ orbit H u) :
    (T.children v).card = (T.children u).card := by
  obtain ⟨g,hg,he⟩ := mem_orbit.mp hv
  simpa only [Fintype.card_coe] using (Fintype.card_congr (carryChildren (ha hg) he)).symm

theorem conjugate (ha : H ≤ T.aut) (hg : g ∈ H) (he : regions X g u = v)
    {k : Perm (T.children u)} (hk : k ∈ T.image H u) :
    (carryChildren (ha hg) he).permCongr k ∈ T.image H v := by
  obtain ⟨l,hl,rfl⟩ := hk
  have hm := H.mul_mem (H.mul_mem hg (show l.val ∈ H from hl)) (H.inv_mem hg)
  have hs : Stable (g*l.val*g⁻¹) v := by
    rw [← move_eq,← he,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.inv_def,
      symm_apply_apply,Perm.mul_apply,move_eq.mpr (mem_scope.mp l.property).1]
  refine ⟨⟨_,T.in_scope (ha hm) hs⟩,hm,?_⟩
  ext w : 1
  rw [permCongr_apply]
  apply Subtype.ext
  change regions X (g*l.val*g⁻¹) w.val =
    regions X g (regions X l.val (regions X g⁻¹ w.val))
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply]

theorem orbit_active (ha : H ≤ T.aut) (hu : u ∈ T.active H) :
    orbit H u ⊆ T.active H := by
  intro v hv
  obtain ⟨g,hg,rfl⟩ := mem_orbit.mp hv
  obtain ⟨hu,hn⟩ := T.mem_active.mp hu
  refine T.mem_active.mpr ⟨T.mem_aut.mp (ha hg) _ hu,fun he => hn (bot_unique ?_)⟩
  intro k hk
  have := T.conjugate ha hg rfl hk
  rw [he,Subgroup.mem_bot] at this
  exact Subgroup.mem_bot.mpr ((carryChildren (ha hg) (u := u) rfl).permCongr.injective
    (this.trans (map_one (carryChildren (ha hg) (u := u) rfl).permCongrHom).symm))

theorem orbit_odd (ha : H ≤ T.aut) (hu : u ∈ T.odd H) : orbit H u ⊆ T.odd H := by
  intro v hv
  obtain ⟨g,hg,rfl⟩ := mem_orbit.mp hv
  classical
  obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨T.mem_aut.mp (ha hg) _ hu,fun he => hn ?_⟩
  intro k hk
  have := he (T.conjugate ha hg rfl hk)
  rwa [Perm.mem_alternatingGroup,Perm.sign_permCongr,← Perm.mem_alternatingGroup] at this

end GI.Auxiliary.SingleExponential.Forest.Tree
