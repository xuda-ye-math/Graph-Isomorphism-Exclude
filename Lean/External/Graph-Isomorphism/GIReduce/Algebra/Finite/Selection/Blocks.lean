module

public import GIReduce.Algebra.Finite.Transport.Conjugate
public import GIReduce.Algebra.Finite.Selection.Orbits
public import GITheory.Group.Blocks.Kernel

@[expose] public section

/-!
# Transitive label systems and a computed block kernel

Coarsen the labels to a maximal proper partition and fix its blocks.
The orbit of each label is the entire label set, so the range ranks
are equal. The solvable primitive order bound applies on the blocks
even if the original action has a large kernel.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    [Fintype (Label B)] [DecidableEq (Label B)] (h : N.action.Normalizes B)
    (xs : List (Label B)) (hx : ∀ i, i ∈ xs) (ht : (N.action.onLabels h).Transitive)

omit [DecidableEq P] [Fintype (Label B)] [DecidableEq (Label B)] in
include ht in
theorem equal_ranks (i j : Label B) : finrank (ZMod p) (part i) = finrank (ZMod p) (part j) := by
  obtain ⟨g,rfl⟩ := ht i j
  rw [part,part,← N.action.move_range h]
  exact (N.action.map_dimension _ g).symm

variable {r : Setoid (Label B)} [DecidableRel r.r]

def blockRows (b : Quotient r) :=
  N.partSum (xs.filter fun i => decide (Quotient.mk r i = b))

omit [DecidableEq P] [Fintype (Label B)] [DecidableEq (Label B)] in
include hx in
theorem blockRows_exact (b : Quotient r) :
    rowSpan (ZMod p) (N.blockRows xs b) = blockSpace part b := by
  apply N.partSum_span
  intro i
  rw [List.mem_filter,and_iff_right (hx i),decide_eq_true_eq]

omit [DecidableEq P] in
def blockFamily [Finite B] (hr : (N.action.onLabels h).Invariant r)
    (ys : List (Quotient r)) (hy : ∀ b, b ∈ ys)
    (s : List N.G) (hs : listGroup s = ((N.action.onLabels h).onBlocks r hr).toPerm.ker)
    (m : ℕ) (hm : m = Nat.card (Quotient r)) (hp : 0 < m) :
    (N.restrict s).Family (N.dimension / m) where
  size := ys.length
  block i := N.blockRows xs (ys.get i)
  spans := by
    change (⨆ i, rowSpan (ZMod p) (N.blockRows xs (ys.get i))) = ⊤
    simp only [N.blockRows_exact xs hx]
    apply top_unique
    refine (blockSpace_spans (r := r) (part (B := B)) (parts_span B)).ge.trans ?_
    apply iSup_le
    intro b
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (hy b)
    exact le_iSup (fun i => blockSpace part (ys.get i)) i
  stable i g := by
    change N.action.subspaces.act (rowSpan (ZMod p) (N.blockRows xs (ys.get i))) g.val =
      rowSpan (ZMod p) (N.blockRows xs (ys.get i))
    rw [N.blockRows_exact xs hx]
    apply Submodule.eq_of_le_of_finrank_le _ (N.action.map_dimension _ g.val).symm.le
    exact blockSpace_preserve part hr _ (hs.le g.property)
      (fun j => (N.action.move_range h j g.val).le)
  width i := by
    change finrank (ZMod p) (rowSpan (ZMod p) (N.blockRows xs (ys.get i))) ≤ _
    rw [N.blockRows_exact xs hx,N.dimension_eq,Nat.le_div_iff_mul_le hp,mul_comm,hm]
    exact blockSpace_rank part ht hr (N.equal_ranks h ht) (parts_rank B) _

def blockChoice [Finite B] [Nontrivial (Label B)] : N.Decision := by
  let ρ := N.action.onLabels h
  let r := Blocks.partition ρ xs N.gens hx
  let hr := Blocks.search_maximal ρ xs N.gens hx N.generated
  let τ := Blocks.blockAction ρ xs N.gens hx N.generated
  let ys := Blocks.blockPoints ρ xs N.gens hx
  have hy := Blocks.blockPoints_cover ρ xs N.gens hx
  let s := N.π.kernelList τ N.points ys N.gens
  have hs : listGroup s = τ.toPerm.ker := by
    rw [show s = _ from rfl,N.π.kernelList_correct τ N.points ys N.gens hy
      (N.π.sum_base_of_faithful τ N.points ys N.full N.faithful _),N.generated,top_inf_eq]
  let m := Fintype.card (Quotient r)
  have hm : m = Nat.card (Quotient r) := Nat.card_eq_fintype_card.symm
  have htwo : 2 ≤ m := hm.symm ▸ hr.card.1
  have hi : (listGroup s).index ≤ m^14 := by
    rw [hs,hm]
    refine primitive_kernel_range (hr.primitive ht)
      (solvable_range_via N.action.left (MonoidHom.id N.G) _ N.solvable ?_)
    intro g hg
    have he := N.action.factors_onEnd g ((N.action.left_eq_one g).mp hg)
    apply (RightAction.block_kernel hr.invariant g).mpr
    intro i
    have hi : ρ.act i g = i := Subtype.ext (Subtype.ext (he i.val.val))
    rw [hi]
  exact .blocks s m htwo hi
    (N.blockFamily h xs hx ht hr.invariant ys hy s hs m hm (Nat.zero_lt_of_lt htwo))

end GI.FiniteAlgebra.Dispatch.Frame
