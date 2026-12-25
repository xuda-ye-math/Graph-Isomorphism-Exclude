module

public import GIReduce.Bound.Ordinary.Enlarge.Frame

@[expose] public section

/-!
# Identifying the row groups of the restoration frame

Each genuine slot is a quotient of the corresponding original row.
The additional slot for the top contributes the trivial group. With
kernel grouping every nontrivial slot is also a quotient of a minimal
row killing the independently available perfect layer.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

abbrev Column (a : x.Slots) := (x.factor a).range

theorem dummy (i : Fin 1) : Subsingleton (x.Column (.inr i)) := by
  constructor
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
  exact Subtype.ext ((x.factor_dummy i g).trans (x.factor_dummy i h).symm)

theorem column_map (a : x.active) :
    (x.Column (.inl a)).map x.view = (x.P.child a.val).range := by
  rw [x.P.child_range]
  apply le_antisymm
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨_,(x.factor_slot a g).symm⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,rfl⟩ := x.unpack.surjective g
  exact ⟨_,⟨u,rfl⟩,x.factor_slot a u⟩

noncomputable def columnEquiv (a : x.active) :
    x.Column (.inl a) ≃* (x.P.child a.val).range :=
  ((x.Column (.inl a)).equivMapOfInjective x.view x.view_injective).trans
    (MulEquiv.subgroupCongr (x.column_map a))

theorem row_factor (a : x.active) :
    ∃ f : x.P.original.Factor a.val →* x.Column (.inl a), Function.Surjective f := by
  let r := (x.P.child a.val).rangeRestrict
  have hk : (x.P.original.coordinate a.val).ker ≤ r.ker := by
    rw [x.P.original.coordinate_ker,MonoidHom.ker_rangeRestrict]
    exact x.P.child_null a.val
  obtain ⟨f,hf⟩ := Simple.descend (x.P.original.coordinate a.val) (QuotientGroup.mk'_surjective _) r hk
  have he : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := (x.P.child a.val).rangeRestrict_surjective y
    exact ⟨_,hf g⟩
  exact ⟨(x.columnEquiv a).symm.toMonoidHom.comp f,(x.columnEquiv a).symm.surjective.comp he⟩

theorem label_onto (a : x.grouped.active) : ∃ i, x.labels.label i = a.val := by
  obtain ⟨t,ht⟩ := (x.grouped.active_iff _).mp a.property
  exact ⟨x.P.owner t,ht⟩

noncomputable def groupedEquiv (a : x.grouped.active) (i : Fin k)
    (hi : x.labels.label i = a.val) :
    (x.P.projected x.labels i).range ≃* x.grouped.Column (.inl a) := by
  unfold Projection.projected
  rw [hi]
  exact (x.grouped.columnEquiv a).symm

theorem grouped_factor (a : x.grouped.active) (i : Fin k) (hi : x.labels.label i = a.val) :
    ∃ f : x.P.original.Factor i →* x.grouped.Column (.inl a), Function.Surjective f := by
  obtain ⟨f,hf,_⟩ := x.P.factor_below x.labels (fun b c => (x.label_iff b c).mpr) i i le_rfl
  let e := x.groupedEquiv a i hi
  exact ⟨e.toMonoidHom.comp f,e.surjective.comp hf⟩

end GI.Faithful.Linked.Presented
