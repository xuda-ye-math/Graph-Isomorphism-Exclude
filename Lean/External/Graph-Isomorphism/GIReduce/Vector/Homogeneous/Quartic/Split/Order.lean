module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Cover
public import GITheory.Vector.Homogeneous.Split.Restriction

@[expose] public section

/-!
# A deterministic enumeration of the block system

Start at the chosen block and traverse the supplied generators in
their given order. Simplicity of the restriction implies transitivity.
The resulting list covers the blocks exactly once, so its ordered
square is a full table without a choice of an order on a finite set.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Script

open GI.Vector.Homogeneous

variable {p d u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {I : Type} [Fintype I] [DecidableEq I]
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)

def labels : List I :=
  let ρ := A.onBlocks S
  (Sift.orbitReps ρ base N.gens).map (ρ.act base)

theorem labels_full (i : I) : i ∈ labels A S base := by
  obtain ⟨g,hg⟩ := A.model.choose.transitive S base i
  obtain ⟨x,hx⟩ := A.onto g.val
  have h : x ∈ listGroup N.gens := N.generated.ge (Subgroup.mem_top _)
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (A.onBlocks S) base N.gens h
  refine List.mem_map.mpr ⟨r,hr,he.trans ?_⟩
  change S.τ.act base (A.denote x) = i
  rw [hx]
  exact hg

theorem labels_nodup : (labels A S base).Nodup :=
  Sift.stages_nodup _ _ _ _

theorem labels_length : (labels A S base).length = Fintype.card I := by
  have hall : (labels A S base).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (labels_full A S base i)
  rw [← List.toFinset_card_of_nodup (labels_nodup A S base),hall,Finset.card_univ]

def pairs := labels A S base ×ˢ labels A S base

theorem pairs_nodup : (pairs A S base).Nodup :=
  (labels_nodup A S base).product (labels_nodup A S base)

theorem pairs_full (i j : I) : (i,j) ∈ pairs A S base :=
  List.mem_product.mpr ⟨labels_full A S base i,labels_full A S base j⟩

theorem pairs_length : (pairs A S base).length = Fintype.card I ^ 2 := by
  rw [pairs,List.length_product,labels_length,pow_two]

end GI.Faithful.Ordinary.Frame.Quartic.Script
