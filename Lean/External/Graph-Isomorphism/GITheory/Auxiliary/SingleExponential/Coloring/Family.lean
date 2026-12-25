module

public import GITheory.Auxiliary.SingleExponential.Coloring.Atoms

@[expose] public section

/-!
# A disjoint invariant family covering all moved points

Take a maximal invariant packing of minimal blocks. A missed nontrivial
orbit would supply another block together with all its translates.
Single fixed points are deliberately left out so that the quotient has
at most half as many letters.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv Forest

variable {X : Type*} {J : Subgroup (Perm X)} {s : Finset X}
  {b : Finset (Finset X)}

structure Family (J : Subgroup (Perm X)) (b : Finset (Finset X)) : Prop where
  atom : ∀ s ∈ b, Atom J s
  separate : ∀ s ∈ b, ∀ t ∈ b, ∀ x ∈ s, x ∈ t → s = t
  stable : ∀ g ∈ J, ∀ u ∈ b, regions X g u ∈ b

theorem Block.separate (h : Block J s) {g k : Perm X} (hg : g ∈ J) (hk : k ∈ J)
    {x : X} (hx : x ∈ regions X g s) (hy : x ∈ regions X k s) :
    regions X g s = regions X k s := by
  have he := h (g⁻¹*k) (J.mul_mem (J.inv_mem hg) hk)
    (k.symm x) (mem_move.mp hy) (by simpa [Perm.inv_def] using mem_move.mp hx)
  apply (regions X g⁻¹).injective
  rw [← Perm.mul_apply,← Perm.mul_apply,← map_mul,← map_mul,inv_mul_cancel,map_one,
    move_eq.mpr he]
  rfl

variable [Fintype X]

theorem exists_atom {x : X} {g : Perm X} (hg : g ∈ J) (hne : g x ≠ x) :
    ∃ s, Atom J s ∧ ∀ y ∈ s, ∃ k ∈ J, k x = y := by
  classical
  let u := Finset.univ.filter fun y => ∃ k ∈ J, k x = y
  have hu (y : X) : y ∈ u ↔ ∃ k ∈ J, k x = y := by simp [u]
  have hs (k : Perm X) (hk : k ∈ J) {y : X} (hy : y ∈ u) : k y ∈ u := by
    obtain ⟨l,hl,rfl⟩ := (hu y).mp hy
    exact (hu _).mpr ⟨k*l,J.mul_mem hk hl,rfl⟩
  have hb : Block J u := fun k hk _ _ _ => move_eq.mp (move_eq_of_mem fun _ => hs k hk)
  have hc : 2 ≤ u.card := Finset.one_lt_card.mpr
    ⟨g x,(hu _).mpr ⟨g,hg,rfl⟩,x,(hu _).mpr ⟨1,J.one_mem,rfl⟩,hne⟩
  obtain ⟨s,⟨hsu,hbs,hcs⟩,hmin⟩ := (Set.toFinite
    {s : Finset X | s ⊆ u ∧ Block J s ∧ 2 ≤ s.card}).exists_minimal ⟨u,le_rfl,hb,hc⟩
  refine ⟨s,⟨hbs,hcs,?_,fun t ht hb hc => hmin ⟨ht.trans hsu,hb,hc⟩ ht⟩,
    fun y hy => (hu _).mp (hsu hy)⟩
  intro y hy z hz
  obtain ⟨p,hp,rfl⟩ := (hu _).mp (hsu hy)
  obtain ⟨q,hq,rfl⟩ := (hu _).mp (hsu hz)
  exact ⟨q*p⁻¹,J.mul_mem hq (J.inv_mem hp),by simp⟩

theorem Family.extend (h : Family J b) (ha : Atom J s)
    (hd : ∀ t ∈ b, ∀ x ∈ s, x ∉ t) :
    ∃ b', Family J b' ∧ b ⊆ b' ∧ s ∈ b' := by
  classical
  let c := Finset.univ.filter fun u => u ∈ b ∨ ∃ g ∈ J, regions X g s = u
  have hc (u : Finset X) : u ∈ c ↔ u ∈ b ∨ ∃ g ∈ J, regions X g s = u := by simp [c]
  refine ⟨c,⟨?_,?_,?_⟩,fun u hu => (hc u).mpr (.inl hu),
    (hc s).mpr (.inr ⟨1,J.one_mem,by simp⟩)⟩
  · intro u hu
    rcases (hc u).mp hu with h'|⟨g,hg,rfl⟩
    · exact h.atom _ h'
    exact ha.move hg
  · have hn (t : Finset X) (ht : t ∈ b) (g : Perm X) (hg : g ∈ J)
        {x : X} (hx : x ∈ t) (hy : x ∈ regions X g s) : False :=
      hd _ (h.stable _ (J.inv_mem hg) _ ht) _ (mem_move.mp hy)
        (mem_move.mpr (by simpa [Perm.inv_def] using hx))
    intro u hu v hv x hx hy
    rcases (hc u).mp hu with hu|⟨g,hg,rfl⟩ <;> rcases (hc v).mp hv with hv|⟨k,hk,rfl⟩
    · exact h.separate _ hu _ hv x hx hy
    · exact False.elim (hn _ hu k hk hx hy)
    · exact False.elim (hn _ hv g hg hy hx)
    exact ha.block.separate hg hk hx hy
  intro g hg u hu
  apply (hc _).mpr
  rcases (hc u).mp hu with hu|⟨k,hk,rfl⟩
  · exact .inl (h.stable _ hg u hu)
  exact .inr ⟨g*k,J.mul_mem hg hk,by rw [map_mul,Perm.mul_apply]⟩

structure Towers (J : Subgroup (Perm X)) (b : Finset (Finset X)) : Prop extends Family J b where
  covers : ∀ g ∈ J, ∀ x, g x ≠ x → ∃ s ∈ b, x ∈ s

theorem towers (J : Subgroup (Perm X)) : ∃ b, Towers J b := by
  classical
  have h0 : Family J ∅ := ⟨by simp,by simp,by simp⟩
  obtain ⟨b,hb,hm⟩ := (Set.toFinite {b | Family J b}).exists_maximal ⟨∅,h0⟩
  change Family J b at hb
  refine ⟨b,hb,fun g hg x hx => ?_⟩
  by_contra hn
  obtain ⟨s,ha,hs⟩ := exists_atom hg hx
  have hd (t : Finset X) (ht : t ∈ b) (y : X) (hy : y ∈ s) (h : y ∈ t) : False := by
    obtain ⟨k,hk,rfl⟩ := hs y hy
    exact hn ⟨_,hb.stable _ (J.inv_mem hk) _ ht,mem_move.mpr h⟩
  obtain ⟨b',hb',hl,hi⟩ := hb.extend ha hd
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ha.large)
  exact hd _ (hm hb' hl hi) y hy hy

end GI.Auxiliary.SingleExponential.Coloring
