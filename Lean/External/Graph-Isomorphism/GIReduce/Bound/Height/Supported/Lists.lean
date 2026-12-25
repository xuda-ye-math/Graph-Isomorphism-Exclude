module

public import GIReduce.Bound.Height.Supported.Duplicate
public import GITheory.Group.Height.Alignment.Compare
public import GIReduce.Abelian.Heavy.Series

@[expose] public section

/-!
# Computing the residual and null lists of a late projection

The original faithful degree suffices for the entire top kernel.
One height computation with trivial denominator supplies the
residuals at all the required cutoffs. Each null list is obtained
by fixing the points of one row before compression.
-/

namespace GI.Faithful.Linked.Presented

open GI.Service GI.Height GI.Height.Compute GI.Vector.Affine.Search

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    (x : Presented d m s k n G Q)

def kernelDomain : Domain x.P.top.ker (Fin m) where
  ρ := RightAction.ofPerm (x.cover.comp x.P.top.ker.subtype)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact x.faithful.comp x.P.top.ker.subtype_injective
  points := List.finRange m
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

theorem row_lives (i : Fin k) : listGroup (x.input.rowGens i) ≤ x.P.top.ker := by
  rw [x.input.rowGens_eq]
  exact fun _ h => h.1

def nullList (i : Fin k) := liftList x.P.top.ker (x.input.rowGens i) (x.row_lives i)

theorem nullList_eq (i : Fin k) : listGroup (x.nullList i) = x.P.original.null i := by
  rw [nullList,liftList_eq,x.input.rowGens_eq]
  rfl

variable [DecidableEq G]

def nullNode (i : Fin k) : Node x.P.top.ker (Fintype.card (Fin m)) where
  group := x.P.original.null i
  normal := x.P.original.null_normal i
  gens := x.kernelDomain.reduce (x.nullList i)
  generated := (x.kernelDomain.reduce_eq _).trans (x.nullList_eq i)
  short := x.kernelDomain.reduce_bound _

theorem null_short (i : Fin k) : (x.nullNode i).gens.length ≤ m^2 := by
  simpa only [Fintype.card_fin] using (x.nullNode i).short

variable [Finite G]

noncomputable def kernelRun := compute x.kernelDomain x.roots x.roots_eq (MonoidHom.id _)
  Function.surjective_id [] (by simp [listGroup])

noncomputable def residualList (t : ℕ) := (x.kernelRun.level t).gens

theorem residualList_eq (t : ℕ) : listGroup (x.residualList t) = residual t x.P.top.ker :=
  x.kernelRun.generators _

theorem residual_short (t : ℕ) : (x.residualList t).length ≤ m^2 := by
  simpa only [Fintype.card_fin,residualList] using (x.kernelRun.level t).short

noncomputable def rowRun (i : Fin k) :=
  compute x.kernelDomain x.roots x.roots_eq (x.P.original.coordinate i)
    (@QuotientGroup.mk'_surjective _ _ _ (x.P.original.null_normal i)) (x.nullNode i).gens
    ((x.nullNode i).generated.trans (x.P.original.coordinate_ker i).symm)

def rowWeight (i : Fin k) :=
  GI.Abelian.Heavy.Compute.total x.kernelDomain x.roots x.roots_eq (x.nullNode i)

theorem rowHeight_eq (i : Fin k) : (x.rowRun i).levels = height (x.Source i) :=
  (x.rowRun i).exact_height

theorem rowWeight_eq (i : Fin k) : x.rowWeight i = mass (x.Source i) :=
  GI.Abelian.Heavy.Compute.total_eq x.kernelDomain x.roots x.roots_eq (x.nullNode i)
    (@QuotientGroup.mk'_surjective _ _ _ (x.P.original.null_normal i)) (x.P.original.coordinate_ker i)

end GI.Faithful.Linked.Presented
