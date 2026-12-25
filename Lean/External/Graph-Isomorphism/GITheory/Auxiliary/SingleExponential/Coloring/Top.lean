module

public import GITheory.Auxiliary.SingleExponential.Coloring.Family

@[expose] public section

/-!
# Block action and the lifted test

The representatives of distinct blocks are distinct. An element preserving
a lifted test must map every representative to the chosen representative
of its image block. No value is required for letters outside the blocks.
-/

namespace GI.Auxiliary.SingleExponential.Coloring.Towers

open Equiv Forest GI.Position.Batches.Mixed

variable {X : Type*}
  {J : Subgroup (Perm X)} {b : Finset (Finset X)} (T : Towers J b)

include T in
theorem disjoint : (↑(Finset.univ : Finset b) : Set b).PairwiseDisjoint Subtype.val := by
  intro u _ v _ h
  exact Finset.disjoint_left.mpr fun x hx hy =>
    h (Subtype.ext (T.separate _ u.property _ v.property x hx hy))

include T in
theorem size [Fintype X] [DecidableEq X] : ∑ s : b, s.val.card ≤ Fintype.card X := by
  rw [← Finset.card_biUnion T.disjoint]
  exact Finset.card_le_univ _

include T in
theorem half [Fintype X] [DecidableEq X] : 2 * Fintype.card b ≤ Fintype.card X := by
  refine le_trans ?_ T.size
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset b))
    (fun s _ => (T.atom _ s.property).large)
  simpa [Nat.mul_comm] using hh

def act : J →* Perm b := induced J.subtype b (fun g => T.stable _ g.property)

@[simp] theorem act_apply (g : J) (s : b) :
    (T.act g s).val = regions X g.val s.val := rfl

def kernel : Subgroup (Perm X) := T.act.ker.map J.subtype

theorem mem_kernel {g : Perm X} :
    g ∈ T.kernel ↔ g ∈ J ∧ ∀ s : b, Stable g s.val := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k.property,(induced_ker _ _ _ _).mp hk⟩
  rintro ⟨hg,hs⟩
  exact ⟨⟨g,hg⟩,(induced_ker _ _ _ _).mpr hs,rfl⟩

theorem kernel_le : T.kernel ≤ J := fun _ h => (T.mem_kernel.mp h).1

theorem kernel_normal : (T.kernel.subgroupOf J).Normal := by
  rw [kernel,Subgroup.subgroupOf,Subgroup.comap_map_eq_self_of_injective J.subtype_injective]
  infer_instance

include T in
theorem representatives : ∃ e : b ↪ X, ∀ s, e s ∈ s.val := by
  have hh (s : b) : s.val.Nonempty := Finset.card_pos.mp
    ((by decide : 0 < 2).trans_le (T.atom _ s.property).large)
  choose f hf using hh
  refine ⟨⟨f,?_⟩,hf⟩
  intro u v he
  exact Subtype.ext (T.separate _ u.property _ v.property _ (hf u) (he.symm ▸ hf v))

theorem project [Fintype X] [DecidableEq X] {g : J} {e : b ↪ X} {c : Paint b} (he : ∀ s, e s ∈ s.val)
    (h : g.val ∈ oriented (transfer e c)) : T.act g ∈ oriented c := by
  apply transfer_le h
  intro s
  have hx : g.val (e s) ∈ Set.range e := by
    by_contra hn
    have := preserves h (e s)
    rw [transfer_out _ _ hn,transfer_at] at this
    contradiction
  obtain ⟨t,ht⟩ := hx
  have hy : g.val (e s) ∈ (T.act g s).val := move_mem.mpr (he s)
  have hts : t = T.act g s := Subtype.ext
    (T.separate _ t.property _ (T.act g s).property _ (he t) (ht.symm ▸ hy))
  exact ht.symm.trans (congrArg e hts)

def image (H : Subgroup (Perm X)) := (H.subgroupOf J).map T.act

theorem image_mono {K H : Subgroup (Perm X)} (h : K ≤ H) : T.image K ≤ T.image H :=
  Subgroup.map_mono (fun _ he => h he)

end GI.Auxiliary.SingleExponential.Coloring.Towers
