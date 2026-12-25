module

public import GIReduce.Vector.Homogeneous.Quartic.System.Relative
public import GIReduce.Vector.Homogeneous.Quartic.System.Reduced
public import GIReduce.Abelian.Types.Labels

@[expose] public section

/-!
# Computing the labels of a normal subgroup from its generators

The rows are lifted to the input permutation cover. The two centralizer
calculations take place in its original coordinates, even if that cover
has an invisible kernel. The reduced center theorem justifies Frobenius
splitting on the homogeneous module, which need not be simple.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.FiniteAlgebra.Solvable GI.Abelian Module
open scoped IsMulCommutative

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

structure Candidate where
  gens : List N.G
  short : gens.length ≤ Fintype.card P ^ 2
  normal : ((listGroup gens).map A.denote).Normal
  below : (listGroup gens).map A.denote ≤ A.top.ker

namespace Candidate

variable {A} (c : A.Candidate)

abbrev B := (listGroup c.gens).map A.denote

instance normalB : c.B.Normal := c.normal

theorem intertwiners :
    N.action.intertwiners (listGroup c.gens) = A.linear.intertwiners c.B := by
  have he (g : N.G) : A.linear.act (A.denote g) = N.action.act g := LinearMap.ext (A.acts g)
  ext T
  rw [N.action.intertwines_iff,A.linear.intertwines_iff]
  constructor
  · rintro h _ ⟨g,hg,rfl⟩
    rw [he]
    exact h g hg
  intro h g hg
  rw [← he]
  exact h _ ⟨g,hg,rfl⟩

theorem span :
    rowSpan (ZMod p) (GI.Vector.Affine.Frame.Types.splitRows N c.gens) =
      (Types.center A.linear c.B).toSubmodule := by
  rw [GI.Vector.Affine.Frame.Types.splitRows_span]
  unfold Types.center
  rw [c.intertwiners]

def data : Coordinates (ZMod p) (Types.center A.linear c.B) :=
  GI.Vector.Affine.Matrix.data N.coords.endomorphisms _ _ c.span

theorem finite : Finite (Types.center A.linear c.B) := by
  have := Types.finite_commutant A.linear c.B
  exact Finite.of_injective _ Types.forget_injective

theorem reduced : IsReduced (Types.center A.linear c.B) := by
  obtain ⟨D,_,_⟩ := A.model
  exact D.center_reduced c.below

def points : List (Types.Index A.linear c.B) := by
  let _ := c.data.decEq
  have := c.finite
  have := c.reduced
  exact (labels c.data).map Types.ofCenter

theorem covers (a : Types.Index A.linear c.B) : a ∈ c.points := by
  let _ := c.data.decEq
  have := c.finite
  have := c.reduced
  exact List.mem_map.mpr ⟨Types.toCenter a,labels_full _ _,rfl⟩

theorem distinct : c.points.Nodup := by
  let _ := c.data.decEq
  have := c.finite
  have := c.reduced
  apply List.Nodup.of_map (fun a : Types.Index A.linear c.B => (Types.toCenter a).val)
  rw [points,List.map_map,labels,List.map_map]
  have he := (List.attach_map_val (l := projections c.data) (f := id)).trans (List.map_id _)
  exact he.symm ▸ projections_nodup c.data

theorem many_iff : 1 < c.points.length ↔ Nontrivial (Types.Index A.linear c.B) := by
  let _ := A.indexEq c.B
  let _ := Fintype.ofList c.points c.covers
  have he : Fintype.card (Types.Index A.linear c.B) = c.points.length :=
    List.toFinset_card_of_nodup c.distinct
  rw [← he,Fintype.one_lt_card_iff_nontrivial]

def restriction (h : Nontrivial (Types.Index A.linear c.B)) : A.Restriction where
  B := c.B
  normal := c.normal
  below := c.below
  many := h
  points := c.points
  covers := c.covers
  distinct := c.distinct

def scan : Option A.Restriction :=
  if h : 1 < c.points.length then some (c.restriction (c.many_iff.mp h)) else none

theorem scan_none : c.scan = none ↔ Subsingleton (Types.Index A.linear c.B) := by
  simp [scan,c.many_iff,not_nontrivial_iff_subsingleton]

theorem scan_found (h : Nontrivial (Types.Index A.linear c.B)) :
    c.scan = some (c.restriction h) := by
  rw [scan,dite_eq_left (c.many_iff.mpr h)]

theorem points_length : c.points.length ≤ u := by
  by_cases h : 1 < c.points.length
  · exact (c.restriction (c.many_iff.mp h)).length_le
  exact (Nat.le_of_not_gt h).trans A.positive

theorem short_bound (hn : N.Bounds n) : c.gens.length ≤ n^12 :=
  c.short.trans ((Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul n 6 2).symm)

end Candidate
end GI.Vector.Homogeneous.Relative
