module

public import GIReduce.Bound.Height.Projection

@[expose] public section

/-!
# Simple kernels of an arbitrary permutation quotient

The output has at most n² entries. Each entry is an explicit
surjection to a simple perfect permutation group of degree at most n
and supplies a compressed kernel intersection on any generated
subgroup. Completeness is up to isomorphism on the target, so
the same kernel can be used in subsequent isomorphism-invariant tests.
-/

namespace GI.Height.Compute

open Service Subgroup Vector.Affine.Search Function

variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) (B : Node G (Fintype.card X))

def simpleMaps :=
  (Scan.run D s hs B).found.filterMap fun x => x.output D s hs

theorem simpleMaps_length : (simpleMaps D s hs B).length ≤ Fintype.card X ^ 2 :=
  (List.length_filterMap_le _ _).trans ((Scan.run D s hs B).length.trans (Scan.run D s hs B).depth)

theorem simpleMaps_sound {y : Projection G (Fintype.card X)}
    (hy : y ∈ simpleMaps D s hs B) : B.group ≤ y.p.ker := by
  obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp hy
  exact ((Scan.run D s hs B).above _ hx).trans (x.output_above D s hs y h)

theorem simpleMaps_complete [IsSimpleGroup H] [Group.IsPerfect H] (q : G →* H)
    (hq : Surjective q) (h : B.group ≤ q.ker) :
    ∃ y ∈ simpleMaps D s hs B, y.Equivalent q := by
  obtain ⟨x,hx,hd⟩ := (Scan.run D s hs B).complete q hq h
  obtain ⟨y,hy,he⟩ := x.output_complete D s hs q hq hd
  exact ⟨y,List.mem_filterMap.mpr ⟨x,hx,hy⟩,he⟩

namespace Projection

variable {n : ℕ} (y : Projection G n)

def restrict := D.reduce (D.ρ.kernelList (y.domain.ρ.comap y.p) D.points y.domain.points s)

theorem restrict_length : (y.restrict D s).length ≤ Fintype.card X ^ 2 := D.reduce_bound _

theorem restrict_eq : listGroup (y.restrict D s) = listGroup s ⊓ y.p.ker := by
  have he : (y.domain.ρ.comap y.p).toPerm = y.domain.ρ.toPerm.comp y.p := by
    ext g x
    simp
  rw [restrict,D.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ y.domain.covers,
    he,MonoidHom.ker_comp_of_injective _ _ y.domain.faithful]
  exact RightAction.sum_base _ _ _ _ D.covers y.domain.covers
    (fun g h _ => D.ρ.eq_of_act_eq D.faithful fun x => (h x).trans (D.ρ.act_one x).symm) _

def kernel := y.restrict D s

theorem kernel_length : (y.kernel D s).length ≤ Fintype.card X ^ 2 := y.restrict_length D s

include hs in
theorem kernel_eq : listGroup (y.kernel D s) = y.p.ker := by
  rw [kernel,restrict_eq,hs,top_inf_eq]

end Projection

end GI.Height.Compute
