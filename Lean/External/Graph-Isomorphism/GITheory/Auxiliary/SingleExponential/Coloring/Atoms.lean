module

public import GITheory.Auxiliary.SingleExponential.Forest.Move
public import GITheory.Auxiliary.SingleExponential.Coloring.Orbit

@[expose] public section

/-!
# Minimal nontrivial blocks

Inside a nonconstant orbit minimize the cardinality of a block containing
at least two letters. Every translate remains minimal. The setwise
stabilizer acts primitively, since a proper invariant class of size at
least two would give a smaller block of the original action.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv Forest GI.Position.Batches.Mixed GI.Primitive

variable {X : Type*} {J : Subgroup (Perm X)} {s t : Finset X}

def Block (J : Subgroup (Perm X)) (s : Finset X) :=
  ∀ g ∈ J, ∀ x ∈ s, g x ∈ s → Stable g s

structure Atom (J : Subgroup (Perm X)) (s : Finset X) : Prop where
  block : Block J s
  large : 2 ≤ s.card
  orbit : ∀ x ∈ s, ∀ y ∈ s, ∃ g ∈ J, g x = y
  minimal : ∀ t ⊆ s, Block J t → 2 ≤ t.card → s ⊆ t

theorem Block.move (h : Block J s) {g : Perm X} (hg : g ∈ J) :
    Block J (regions X g s) := by
  intro p hp x hx hpx
  have hu := h (g⁻¹*p*g) (J.mul_mem (J.mul_mem (J.inv_mem hg) hp) hg)
    (g.symm x) (mem_move.mp hx) (by
      simpa [Perm.inv_def] using mem_move.mp hpx)
  intro y
  rw [mem_move,mem_move]
  simpa [Perm.inv_def] using hu (g.symm y)

theorem Atom.move (h : Atom J s) {g : Perm X} (hg : g ∈ J) :
    Atom J (regions X g s) := by
  refine ⟨h.block.move hg,by rw [move_card]; exact h.large,?_,?_⟩
  · intro x hx y hy
    obtain ⟨p,hp,he⟩ := h.orbit _ (mem_move.mp hx) _ (mem_move.mp hy)
    exact ⟨g*p*g⁻¹,J.mul_mem (J.mul_mem hg hp) (J.inv_mem hg),by
      rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_def,he,apply_symm_apply]⟩
  intro t ht hb hc
  have hs : regions X g⁻¹ t ⊆ s := by
    intro x hx
    have hy := ht (show g x ∈ t from mem_move.mp hx)
    exact move_mem.mp hy
  have hsub := h.minimal _ hs (hb.move (J.inv_mem hg)) (by rwa [move_card])
  intro x hx
  simpa [Perm.inv_def] using mem_move.mp (hsub (mem_move.mp hx))

abbrev localGroup (J : Subgroup (Perm X)) (s : Finset X) : Subgroup (Perm s) :=
  (restrict J (s : Set X)).range

theorem Atom.primitive (h : Atom J s) : (action (localGroup J s)).Primitive := by
  classical
  have hnt : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact h.large)
  refine ⟨?_,hnt,?_⟩
  · intro x y
    obtain ⟨p,hp,he⟩ := h.orbit _ x.property _ y.property
    let g : setwise J s := ⟨p,hp,fun z =>
      (h.block p hp x.val x.property (he.symm ▸ y.property) z).symm⟩
    let u : localGroup J s := ⟨restrict J s g,g,rfl⟩
    exact ⟨u⁻¹,Subtype.ext he⟩
  intro r hr
  by_cases hd : ∀ x y, r x y → x = y
  · left
    exact Setoid.ext fun x y => ⟨hd _ _,fun e => by
      change x = y at e
      subst y
      exact r.refl x⟩
  push Not at hd
  obtain ⟨x,y,he,hxy⟩ := hd
  let t := s.filter fun z => ∃ hz : z ∈ s, r x ⟨z,hz⟩
  have hm (z : s) : z.val ∈ t ↔ r x z :=
    ⟨fun e => (Finset.mem_filter.mp e).2.choose_spec,
      fun e => Finset.mem_filter.mpr ⟨z.property,z.property,e⟩⟩
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hc : 2 ≤ t.card := Finset.one_lt_card.mpr
    ⟨x.val,(hm x).mpr (r.refl _),y.val,(hm y).mpr he,Subtype.val_injective.ne hxy⟩
  have hb : Block J t := by
    intro p hp z hz hpz
    have hs := h.block p hp z (ht hz) (ht hpz)
    let g : setwise J s := ⟨p,hp,fun w => (hs w).symm⟩
    let u : localGroup J s := ⟨restrict J s g,g,rfl⟩
    have hu (a b : s) : r a b ↔ r (u.val a) (u.val b) :=
      ⟨fun hab => hr hab u⁻¹,fun hab => by
        have := hr hab u
        change r (u.val.symm (u.val a)) (u.val.symm (u.val b)) at this
        simpa using this⟩
    let a : s := ⟨z,ht hz⟩
    have hxa := (hm a).mp hz
    have hxua := (hm (u.val a)).mp hpz
    intro w
    by_cases hw : w ∈ s
    · let b : s := ⟨w,hw⟩
      change (u.val b).val ∈ t ↔ b.val ∈ t
      rw [hm (u.val b),hm b]
      exact ⟨fun e => r.trans hxa ((hu a b).mpr (r.trans (r.symm hxua) e)),
        fun e => r.trans hxua ((hu a b).mp (r.trans (r.symm hxa) e))⟩
    exact iff_of_false (fun e => hw ((hs w).mp (ht e))) (fun e => hw (ht e))
  have he' := h.minimal _ ht hb hc
  right
  exact Setoid.eq_top_iff.mpr fun a b =>
    r.trans (r.symm ((hm a).mp (he' a.property))) ((hm b).mp (he' b.property))

end GI.Auxiliary.SingleExponential.Coloring
