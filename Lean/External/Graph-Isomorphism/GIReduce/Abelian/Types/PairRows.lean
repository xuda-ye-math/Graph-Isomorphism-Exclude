module

public import GITheory.Abelian.Types.Criterion
public import GIReduce.Vector.Affine.Principal.Adjoin

@[expose] public section

/-!
# Row operations on the joint operator algebra

List both orientations of the generators once. Closing the resulting
pairs under algebra operations gives the joint image of the group algebra.
Its coordinate count is controlled by the sum of the two squared widths.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra Module

variable {F G V M : Type*} [Field F] [Group G]
    [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]

def paired (c : Coordinates F M) (d : Coordinates F V) : Coordinates F (M × V) where
  gens := c.gens.map (LinearMap.inl F M V) ++ d.gens.map (LinearMap.inr F M V)
  tests := (c.tests.map fun t => t.comp (LinearMap.fst F M V)) ++
    (d.tests.map fun t => t.comp (LinearMap.snd F M V))
  spans := by
    let L := LinearMap.inl F M V
    let R := LinearMap.inr F M V
    let U := rowSpan F (c.gens.map L ++ d.gens.map R)
    have hl : (rowSpan F c.gens).map L ≤ U := by
      rw [← Coordinates.rowSpan_image]
      exact Submodule.span_le.mpr (fun _ h => row_mem (List.mem_append_left _ h))
    have hr : (rowSpan F d.gens).map R ≤ U := by
      rw [← Coordinates.rowSpan_image]
      exact Submodule.span_le.mpr (fun _ h => row_mem (List.mem_append_right _ h))
    rw [c.spans] at hl
    rw [d.spans] at hr
    refine top_unique ?_
    rintro ⟨x,y⟩ _
    have h := U.add_mem (hl ⟨x,Submodule.mem_top,rfl⟩) (hr ⟨y,Submodule.mem_top,rfl⟩)
    simpa [L,R,U] using h
  separates z hz := Prod.ext
    (c.separates z.1 fun t ht => hz _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))
    (d.separates z.2 fun t ht => hz _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))

variable (σ : LinearRight F G M) (ρ : LinearRight F G V) (s : List G)

def signed : List (Pairs F M V) := (s ++ s.map Inv.inv).map (pair σ ρ)

theorem signed_length : (signed σ ρ s).length = 2 * s.length := by
  simp only [signed,List.length_map,List.length_append,two_mul]

theorem signed_span :
    Algebra.adjoin F {x | x ∈ signed σ ρ s} = operators σ ρ (listGroup s) := by
  let B := Algebra.adjoin F {x | x ∈ signed σ ρ s}
  have hi (g : G) (hg : g ∈ s ++ s.map Inv.inv) : pair σ ρ g ∈ B :=
    Algebra.subset_adjoin (List.mem_map.mpr ⟨g,hg,rfl⟩)
  let D : Subgroup G := {
    carrier := {g | pair σ ρ g ∈ B ∧ pair σ ρ g⁻¹ ∈ B}
    one_mem' := by simp only [Set.mem_ofPred_eq,inv_one,pair_one,B.one_mem,and_self]
    mul_mem' := by
      intro g h hg hh
      change pair _ _ _ ∈ B ∧ pair _ _ _ ∈ B
      rw [pair_mul,mul_inv_rev,pair_mul]
      exact ⟨B.mul_mem hh.1 hg.1,B.mul_mem hg.2 hh.2⟩
    inv_mem' := by
      intro g hg
      exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩ }
  have he : listGroup s ≤ D :=
    (Subgroup.closure_le _).mpr fun g hg =>
      ⟨hi _ (List.mem_append_left _ hg),hi _
        (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩))⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    apply pair_mem
    rcases List.mem_append.mp hg with h|h
    · exact Subgroup.subset_closure h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact (listGroup s).inv_mem (Subgroup.subset_closure hk)
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact (he g.property).1

variable [DecidableEq F] [FiniteDimensional F M] [FiniteDimensional F V]
    (c : Coordinates F M) (d : Coordinates F V)

def algebraRows : List (Pairs F M V) :=
  GI.Vector.Affine.Matrix.adjoin (paired c.endomorphisms d.endomorphisms) (signed σ ρ s)

theorem algebra_length :
    (algebraRows σ ρ s c d).length ≤
      c.gens.length * c.tests.length + d.gens.length * d.tests.length + 1 := by
  apply (GI.Vector.Affine.Matrix.adjoin_length _ _).trans
  simp only [paired,List.length_append,List.length_map,c.end_lengths.2,d.end_lengths.2]
  exact le_rfl

theorem algebra_span :
    rowSpan F (algebraRows σ ρ s c d) = (operators σ ρ (listGroup s)).toSubmodule := by
  rw [algebraRows,GI.Vector.Affine.Matrix.adjoin_span,signed_span]

end GI.Abelian.Types
