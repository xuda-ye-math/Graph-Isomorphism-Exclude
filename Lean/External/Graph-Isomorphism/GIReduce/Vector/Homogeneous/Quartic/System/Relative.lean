module

public import GIReduce.Vector.Homogeneous.Quartic.System.Program
public import GIReduce.Abelian.Types.Ordinary.Quartic.Relative

@[expose] public section

/-!
# Primitive and cyclic tests for a relative homogeneous task

A normal subgroup with more than one isotypic label gives the split
alternative. The permutation program for that alternative uses exactly
the input generators of the cover. Selecting the subgroup and producing
its list of labels are separate from this partition charge.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram GI.Abelian Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

structure Restriction where
  B : Subgroup A.G
  normal : B.Normal
  below : B ≤ A.top.ker
  many : Nontrivial (Types.Index A.linear B)
  points : List (Types.Index A.linear B)
  covers : ∀ x, x ∈ points
  distinct : points.Nodup

attribute [instance] Restriction.normal Restriction.many

abbrev Test := Split.Cyclic A.top.ker d u ⊕ A.Restriction

theorem generated : listGroup (N.gens.map A.denote) = ⊤ := by
  rw [listGroup_map,N.generated,Subgroup.map_top,MonoidHom.range_eq_top.mpr A.onto]

@[instance_reducible] def indexEq (B : Subgroup A.G) : DecidableEq (Types.Index A.linear B) :=
  let _ := N.coords.endomorphisms.decEq
  Function.Injective.decidableEq (f := fun a : Types.Index A.linear B => a.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

namespace Restriction

variable {A} (v : A.Restriction)

def roster : Split.Labels A.linear v.B where
  points := v.points
  covers := v.covers
  distinct := v.distinct
  generators := N.gens.map A.denote
  generates := A.generated

def branch : Split.Branch A.linear A.top.ker :=
  let _ := A.indexEq v.B
  v.roster.construct v.below (A.model.elim fun D _ => ⟨D⟩)

def price := Split.Probe.price v.points.length N.gens.length

theorem length_le : v.points.length ≤ u := by
  let _ := A.indexEq v.B
  obtain ⟨D,_,he⟩ := A.model
  exact (v.roster.length_le v.below D).trans he.le

theorem price_le (hn : N.Bounds n) : v.price ≤ n^96 := by
  obtain ⟨D,_,he⟩ := A.model
  have hu : u ≤ N.dimension := by
    rw [N.dimension_eq,← he]
    exact LinearMap.finrank_le_finrank_of_injective D.diagonal_injective
  exact Split.Probe.price_le hn.large (v.length_le.trans (hu.trans hn.dimension)) hn.gens

def program :=
  let _ := A.indexEq v.B
  let _ := v.roster.finite
  Split.Probe.program v.points N.gens

theorem program_iff (x y : Types.Index A.linear v.B) :
    let _ := A.indexEq v.B
    (x,y) ∈ v.program.run (service ((Types.action A.linear v.B).comap A.denote)) ↔
      v.roster.relation x y := by
  let _ := A.indexEq v.B
  let _ := v.roster.finite
  exact Split.Probe.program_iff (Types.action A.linear v.B) A.denote v.points N.gens v.covers x y

theorem requests :
    let _ := A.indexEq v.B
    (v.program.requests (service ((Types.action A.linear v.B).comap A.denote))).length ≤
      v.price := by
  let _ := A.indexEq v.B
  let _ := v.roster.finite
  exact Split.Probe.requests (Types.action A.linear v.B) A.denote v.points N.gens v.covers

end Restriction

def decideSystem (v : A.Test) : Split.Decision A.linear A.top.ker d u :=
  v.map id Restriction.branch

def testPrice (v : A.Test) := v.elim (fun _ => 1) Restriction.price

theorem test_price (v : A.Test) (hn : N.Bounds n) : A.testPrice v ≤ n^96 := by
  cases v with
  | inl _ => exact Nat.one_le_pow _ _ ((by decide : 1 ≤ 16).trans hn.large)
  | inr v => exact v.price_le hn

end GI.Vector.Homogeneous.Relative
