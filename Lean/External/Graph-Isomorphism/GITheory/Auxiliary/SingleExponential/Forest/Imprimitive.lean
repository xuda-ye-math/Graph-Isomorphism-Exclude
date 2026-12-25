module

public import GITheory.Auxiliary.SingleExponential.Forest.Orbit

@[expose] public section

/-!
# Invariant refinement of an imprimitive local action

Add all translates of one nontrivial proper block of children.
Two translates with the same parent are either equal or disjoint.
The resulting tree keeps the whole group and strictly lowers the bank.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {u : Finset X}

theorem translate_eq {A : Finset (T.children u)} (ha : H ≤ T.aut)
    (hb : Coloring.Block (T.image H u) A)
    {g k : Perm X} (hg : g ∈ H) (hk : k ∈ H)
    (he : regions X g u = regions X k u)
    {x : X} (hx : x ∈ regions X g (join A)) (hy : x ∈ regions X k (join A)) :
    regions X g (join A) = regions X k (join A) := by
  have hs : Stable (k⁻¹ * g) u := move_eq.mp (by
    rw [map_mul,Perm.mul_apply,he,map_inv,Perm.inv_def,symm_apply_apply])
  have ht := join_block ha hb (H.mul_mem (H.inv_mem hk) hg) hs (mem_move.mp hx)
    (by simpa only [Perm.mul_apply,Perm.inv_def,apply_symm_apply] using mem_move.mp hy)
  have heq := move_eq.mpr ht
  rw [map_mul,Perm.mul_apply,map_inv,Perm.inv_def] at heq
  exact (regions X k).symm_apply_eq.mp heq

theorem insert_orbit (ha : H ≤ T.aut) (hu : u ∈ T.active H)
    {A : Finset (T.children u)} (hp : T.Patch u (join A))
    (hb : Coloring.Block (T.image H u) A) :
    T.Insertion H (orbit H (join A)) := by
  constructor
  · intro r hr
    obtain ⟨g,hg,rfl⟩ := mem_orbit.mp hr
    exact ⟨_,orbit_active ha hu (mem_orbit.mpr ⟨g,hg,rfl⟩),hp.move (ha hg)⟩
  intro r hr s hs x hx hy
  obtain ⟨g,hg,rfl⟩ := mem_orbit.mp hr
  obtain ⟨k,hk,rfl⟩ := mem_orbit.mp hs
  rcases (hp.move (ha hg)).compatible (hp.move (ha hk)) hx hy with he|he
  · exact .inl (translate_eq ha hb hg hk he hx hy).le
  exact he

theorem imprimitive (ha : H ≤ T.aut) (hu : u ∈ T.active H)
    (hn : ¬ (Primitive.action (T.image H u)).Primitive) :
    ∃ U : Tree X, T.Step H U H ∧ U.bank H < T.bank H := by
  obtain ⟨A,hc,hne,hb⟩ := block_of_imprimitive (T.mem_active.mp hu).2 hn
  have d := insert_orbit ha hu (join_patch (T.active_node hu) hc hne) hb
  have h := d.refinement (le_refl H)
  exact ⟨d.extend,h.relabel (d.valid ha (fun _ hg _ => stable_orbit hg)),
    h.strict (d.strict ⟨_,self_orbit _ _⟩)⟩

end GI.Auxiliary.SingleExponential.Forest.Tree
