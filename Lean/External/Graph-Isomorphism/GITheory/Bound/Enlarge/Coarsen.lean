module

public import GITheory.Bound.Enlarge.Class
public import GITheory.Bound.Diagonal.Criterion

@[expose] public section

/-!
# Coarsening by the invariant kernel classes

The same original point action gives a projection with one row per
class. A pointwise kernel is unchanged by grouping equal kernels.
For exact classes, the old class support is exactly the subgroup
supported on the corresponding new row.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I J X : Type*} [Group G] [Group Q] (P : Projection G Q I X)
    (A : Grouping P.original J)

def coarsen : Projection G Q J X where
  top := P.top
  onto := P.onto
  rows := A.action.toPerm
  points := P.points
  owner x := A.label (P.owner x)
  moves := by
    intro g x
    have he := A.coherent (P.owner x) (P.top g)⁻¹
    change A.label ((P.rows (P.top g)⁻¹)⁻¹ (P.owner x)) = _ at he
    rw [map_inv,inv_inv] at he
    rw [P.moves]
    exact he

theorem coarsen_kernel (i : I) :
    (P.coarsen A).original.rowKernel (A.label i) = P.original.rowKernel i := by
  rw [← A.same_kernel]
  ext g
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rintro x ⟨j,hj,hx⟩
    exact h.2 x ((congrArg A.label (show P.owner x = j from hx)).trans hj)
  intro h
  exact ⟨h.1,fun x hx => h.2 x ⟨P.owner x,hx,rfl⟩⟩

theorem coarsen_null (i : I) :
    (P.coarsen A).original.null (A.label i) = P.original.null i := by
  ext g
  change g.val ∈ (P.coarsen A).original.rowKernel (A.label i) ↔ _
  rw [P.coarsen_kernel]
  rfl

theorem supports_coarsen
    (ha : ∀ i j, P.original.rowKernel i = P.original.rowKernel j → A.label i = A.label j)
    (i : I) (g : P.top.ker)
    (hg : g ∈ P.original.supports i) :
    g.val ∈ (P.coarsen A).original.supported (A.label i) := by
  refine ⟨g.property,?_⟩
  rintro x ⟨q,hq,hx⟩
  have he : A.label (P.owner x) ≠ A.label i := fun h => hq
    ((show A.label (P.owner x) = q from hx).symm.trans h)
  have hm := (P.original.supports_iff i g).mp hg (P.owner x)
  exact (hm (fun h => he (ha _ _ h))).2 x rfl

end GI.Faithful.Linked.Projection
