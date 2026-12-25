module

public import GIReduce.Bound.Height.AlignedTables.Displayed

@[expose] public section

/-!
# The action of an intrinsic row factor on the displayed points

The action agrees with the corresponding patch in the independent
cover. Restricting to either a side or a common subgroup commutes
with this identification.
-/

namespace GI.Faithful.Linked.Presented

open Function GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

noncomputable def realize (i : Fin k) : x.Source i →* Perm n :=
  (x.Local i).subtype.comp (x.concrete i).toMonoidHom

theorem realize_injective (i : Fin k) : Injective (x.realize i) :=
  (x.Local i).subtype_injective.comp (x.concrete i).injective

theorem realize_coordinate (i : Fin k) (g : x.P.top.ker) :
    x.realize i (x.P.original.coordinate i g) = x.P.cut i g := rfl

theorem realize_rows (i : Fin k) (g : x.P.read.ker) :
    x.realize i (Copies.rows x.P g i) = x.P.value (x.P.patch i g).val := by
  obtain ⟨y,hy,he⟩ := x.P.replay g.val i
  let u : x.P.top.ker := ⟨y,hy.trans g.property⟩
  have ht : Copies.rows x.P g i = x.P.original.coordinate i u :=
    ((x.P.rows_equal _ _ _).mpr (fun t ht => (he t ht).symm)).trans (Copies.prior x.P u i)
  rw [ht,x.realize_coordinate]
  apply Equiv.ext
  intro t
  by_cases hx : x.P.owner t = i
  · rw [x.P.cut_inside i _ hx,x.P.patch_inside i _ hx]
    exact he t hx
  rw [x.P.cut_outside i _ hx,x.P.patch_outside i _ hx]

theorem realize_outside (i : Fin k) (g : x.Source i) {p : Fin n}
    (hp : x.P.owner p ≠ i) : x.realize i g p = p := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (x.P.original.null i) g
  exact x.P.cut_outside i u hp

theorem realize_owner (i : Fin k) (g : x.Source i) (p : Fin n) :
    x.P.owner (x.realize i g p) = x.P.owner p := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (x.P.original.null i) g
  change x.P.owner (x.P.cut i u p) = _
  by_cases hp : x.P.owner p = i
  · erw [x.P.cut_inside i _ hp,x.P.stays]
  erw [x.P.cut_outside i _ hp]

variable {x}

theorem Side.realize (A : x.Side) (i : Fin k) (y : A.presented.Source i) :
    A.presented.realize i y = (A.identify i y).val.val := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (A.projection.original.null i) y
  rfl

theorem Common.realize (C : x.Common) (i : Fin k) (y : C.presented.Source i) :
    C.presented.realize i y = x.realize i (C.row i y) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (C.projection.original.null i) y
  change C.projection.cut i g = x.realize i (Copies.rows x.P (C.kernel g) i)
  rw [x.realize_rows]
  rfl

end GI.Faithful.Linked.Presented
