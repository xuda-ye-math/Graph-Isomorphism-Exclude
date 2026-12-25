module

public import GITheory.Auxiliary.SingleExponential.Forest.BroadStep

@[expose] public section

/-!
# Simultaneous binary refinements

Insert two complementary patches over each selected top. The new
children of the old top are exactly the two patches, each fixed by the
new group. Every new top in the old domain therefore lies in one piece.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H K : Subgroup (Perm X)} {A : Finset (Finset X)}

structure Bisect (T : Tree X) (H K : Subgroup (Perm X)) (A : Finset (Finset X)) where
  valid : H ≤ T.aut
  le : K ≤ H
  tops : A ⊆ T.tops H
  piece : A → Bool → Finset X
  patch : ∀ v b, T.Patch v.val (piece v b)
  cover : ∀ v, piece v true ∪ piece v false = v.val
  apart : ∀ v, Disjoint (piece v true) (piece v false)
  fixed : ∀ v b, Fixed K (piece v b)
  size : ∀ v b, 3 * (piece v b).card ≤ 2 * v.val.card

namespace Bisect

variable (B : T.Bisect H K A)

def extra : Finset (Finset X) := Finset.univ.image fun t : A × Bool => B.piece t.1 t.2

theorem mem_extra {r : Finset X} : r ∈ B.extra ↔ ∃ v b, B.piece v b = r := by
  simp [extra]

theorem separate (v : A) (b : Bool) : Disjoint (B.piece v b) (B.piece v (!b)) := by
  cases b
  · exact (B.apart v).symm
  exact B.apart v

theorem inside (v : A) {x : X} (hx : x ∈ v.val) : ∃ b, x ∈ B.piece v b := by
  rw [← B.cover v,Finset.mem_union] at hx
  exact hx.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

theorem insertion : T.Insertion H B.extra := by
  constructor
  · intro r hr
    obtain ⟨v,b,rfl⟩ := B.mem_extra.mp hr
    exact ⟨_,(T.mem_tops.mp (B.tops v.property)).1,B.patch v b⟩
  intro r hr s hs x hx hy
  obtain ⟨v,b,rfl⟩ := B.mem_extra.mp hr
  obtain ⟨w,c,rfl⟩ := B.mem_extra.mp hs
  rcases (B.patch v b).compatible (B.patch w c) hx hy with he|he
  · obtain rfl : v = w := Subtype.ext he
    by_cases e : b = c
    · exact .inl (e ▸ Finset.Subset.refl _)
    have : c = !b := by cases b <;> cases c <;> simp_all
    exact False.elim (Finset.disjoint_left.mp (B.separate v b) hx (this ▸ hy))
  exact he

abbrev result := B.insertion.extend

theorem refinement : T.Refines H B.result K := B.insertion.refinement B.le

theorem invariant : K ≤ B.result.aut := by
  apply B.insertion.valid (B.le.trans B.valid)
  intro g hg r hr
  obtain ⟨v,b,rfl⟩ := B.mem_extra.mp hr
  rw [move_eq.mpr (B.fixed v b _ hg)]
  exact B.mem_extra.mpr ⟨_,_,rfl⟩

theorem binary (v : A) {w : Finset X} (hw : w ∈ B.result.children v.val) :
    ∃ b, w = B.piece v b := by
  obtain ⟨hn,hle,hmax⟩ := B.result.child.mp hw
  obtain ⟨x,hx⟩ := B.result.inhabited _ hn
  obtain ⟨b,hb⟩ := B.inside v (hle.1 hx)
  have hn' (b : Bool) : B.piece v b ∈ B.result.nodes :=
    B.insertion.added (B.mem_extra.mpr ⟨_,_,rfl⟩)
  have hsub (c : Bool) {y : X} (hy : y ∈ w) (hc : y ∈ B.piece v c) :
      B.piece v c ⊆ w := by
    rcases B.result.nested _ hn _ (hn' c) y hy hc with he|he
    · exact hmax _ (hn' c) he (B.patch v c).below
    exact he
  have h := hsub b hx hb
  refine ⟨b,Finset.Subset.antisymm ?_ h⟩
  intro y hy
  obtain ⟨c,hc⟩ := B.inside v (hle.1 hy)
  by_cases he : c = b
  · exact he ▸ hc
  have hk := hsub c hy hc
  apply False.elim
  apply hle.2
  rw [← B.cover v]
  cases b <;> cases c <;> first | contradiction | exact Finset.union_subset h hk |
    exact Finset.union_subset hk h

theorem idle (v : A) : B.result.image K v.val = ⊥ := by
  apply (B.result.quiet B.invariant).mpr
  intro g hg _ w hw
  obtain ⟨b,rfl⟩ := B.binary v hw
  exact B.fixed v b _ hg

theorem smaller (v : A) {w : Finset X} (hw : w ∈ B.result.tops K) (hle : w ⊆ v.val) :
    3 * w.card ≤ 2 * v.val.card := by
  have hn : w ≠ v.val := fun e =>
    (B.result.mem_active.mp (B.result.mem_tops.mp hw).1).2 (e.symm ▸ B.idle v)
  obtain ⟨c,hc,hl⟩ := B.result.below (B.result.top_node hw) (lt_of_le_of_ne hle hn)
  obtain ⟨b,rfl⟩ := B.binary v hc
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hl)).trans (B.size v b)

theorem step {a : ℕ} (ha : 0 < a) (hn : 0 < Fintype.card X) (hc : ∀ v ∈ A, a ≤ v.card)
    (hl : Fintype.card X ≤ 12 * ∑ v ∈ A, v.card) (hi : K.relIndex H ≤ 2 ^ a) :
    T.Step H B.result K ∧ B.result.bank K < T.bank H := by
  have h := B.refinement
  have hh := h.fits.support_drop (T.separate H) (B.result.separate _) B.tops hn hc hl
    (fun v hv _ hw => B.smaller ⟨v,hv⟩ (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2)
  have := h.local_mono
  have := h.broad_mono
  refine ⟨h.step B.invariant hi ?_,?_⟩ <;> unfold bank support <;> omega

end Bisect
end GI.Auxiliary.SingleExponential.Forest.Tree
