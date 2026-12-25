module

public import GIReduce.Bound.Height.Run
public import GIReduce.Bound.Height.Detect.Price
public import GITheory.Group.Maps.Cover

@[expose] public section

/-!
# Unconditional height and residual computation on permutation covers

No presentation of the target group is inspected. The input consists
of a faithful permutation domain, generators of its group, and generators
of the denominator. The surjection relates these data to their intended
group. No composition-factor bound or classification input is required.
The fixed price coefficients may be used as constants by a RAM program.
The proof does not evaluate the catalog order maximum in Lean.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] [Finite H] {n : ℕ}

namespace Run

variable {π : G →* H} (r : Run π n)

def level (i : ℕ) := r.track.entry (min i r.levels)

theorem level_eq (i : ℕ) : (r.level i).group = (residual i H).comap π := by
  rw [level,r.track.valid _ (min_le_right _ _)]
  by_cases hi : i ≤ r.levels
  · rw [min_eq_left hi]
  have h := le_of_not_ge hi
  rw [min_eq_right h,r.exact_height,residual.ends.mpr le_rfl,
    residual.ends.mpr (r.exact_height.ge.trans h)]

theorem generators (i : ℕ) :
    listGroup (r.level i).gens = (residual i H).comap π :=
  (r.level i).generated.trans (r.level_eq _)

theorem images (hπ : Surjective π) (i : ℕ) :
    listGroup ((r.level i).gens.map π) = residual i H := by
  rw [listGroup_map,r.generators,map_comap_eq_self_of_surjective hπ]

end Run

variable [Fintype X] [DecidableEq X] [DecidableEq G]

noncomputable def compute (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (π : G →* H) (hπ : Surjective π) (k : List G) (hk : listGroup k = π.ker) :
    Run π (Fintype.card X) :=
  let K : Node G (Fintype.card X) :=
    ⟨π.ker,inferInstance,D.reduce k,(D.reduce_eq _).trans hk,D.reduce_bound _⟩
  Run.compute hπ pricer D s hs K rfl

variable (c : Cover (Fin n))

def domain : Domain c.group (Fin n) where
  ρ := c.action
  faithful := c.action_faithful
  points := List.finRange n
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

noncomputable def cover : Run c.project (Fintype.card (Fin n)) :=
  compute (domain c) c.generators c.generated c.project c.project_surjective
    c.relations (c.denominator_generated.trans c.ker_project.symm)

theorem levels : (cover c).levels = height c.denote := (cover c).exact_height

theorem bound : (cover c).levels ≤ 256 * multiplier * n := by
  simpa only [Fintype.card_fin,levels] using Run.fuel c.project_surjective (domain c)

theorem exact (i : ℕ) :
    listGroup ((cover c).level i).gens = (residual i c.denote).comap c.project :=
  (cover c).generators _

theorem short (i : ℕ) : ((cover c).level i).gens.length ≤ n ^ 2 := by
  simpa only [Fintype.card_fin] using ((cover c).level i).short

end GI.Height.Compute

