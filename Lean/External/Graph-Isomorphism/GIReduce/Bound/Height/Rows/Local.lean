module

public import GIReduce.Bound.Height.Rows.Presented
public import GIReduce.Bound.Height.Rows.Fixed

@[expose] public section

/-!
# The actual local group of a row

The row image is taken on the entire point domain, fixing the complement
pointwise. Its kernel on the witness is the intersection of just those
simple kernels indexed by this orbit.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b)

noncomputable abbrev P := ((x.projection b).cut r).range

noncomputable abbrev rowMap : x.S →* x.P b r := ((x.projection b).cut r).rangeRestrict

theorem rowMap_onto : Surjective (x.rowMap b r) :=
  ((x.projection b).cut r).rangeRestrict_surjective

theorem rowMap_ker (g : x.S) :
    x.rowMap b r g = 1 ↔ ∀ a : x.Orbit b r, F.FixedAt b g.val.val a.val := by
  have he : x.rowMap b r g = 1 ↔ (x.projection b).cut r g = 1 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he,x.cut_iff]
  exact ⟨fun h a i => h ⟨a.val,i⟩ a.property,fun h p hp => h ⟨p.1,hp⟩ p.2⟩

theorem rowMap_inner (g : x.S) (w : F.Total) (hg : g.val.val = w.val) :
    x.rowMap b r g = 1 ↔ ∀ a : x.Orbit b r, F.axisMap a.val.val w = 1 := by
  rw [x.rowMap_ker,hg]
  exact forall_congr' fun a => F.fixedAt_inner b a.val w

def Contains : Prop :=
  ∀ w : j.cover.group, w ∈ (F.partSlice (some b)).group → w ∈ x.D

variable (h : x.Contains b)

def includePart (h : x.Contains b) : F.partPre (some b) →* x.S where
  toFun w := ⟨⟨w.val.val,h _ w.property⟩,(x.kernel_iff _).mpr (F.witnessSlice_le w.val.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def inner (h : x.Contains b) := (x.rowMap b r).comp (x.includePart b h)

noncomputable abbrev core (h : x.Contains b) := (x.inner b r h).range

theorem inner_iff (w : F.partPre (some b)) :
    x.inner b r h w = 1 ↔ ∀ a : x.Orbit b r, F.activeMap b a.val w = 1 :=
  x.rowMap_inner b r (x.includePart b h w) w.val rfl

noncomputable def conjugate (g : x.S) (w : F.partPre (some b)) : F.partPre (some b) :=
  ⟨MulAut.conjNormal g.val.val w.val,(F.partSlice (some b)).normal.conj_mem _ w.property _⟩

theorem include_conjugate (g : x.S) (w : F.partPre (some b)) :
    x.includePart b h (x.conjugate b g w) =
      g * x.includePart b h w * g⁻¹ := rfl

theorem inner_conjugate (g : x.S) (w : F.partPre (some b)) :
    x.inner b r h (x.conjugate b g w) =
      x.rowMap b r g * x.inner b r h w * (x.rowMap b r g)⁻¹ := by
  rw [inner,MonoidHom.comp_apply,x.include_conjugate,map_mul,map_mul,map_inv,MonoidHom.comp_apply]

instance core_normal : (x.core b r h).Normal where
  conj_mem := by
    rintro _ ⟨w,rfl⟩ g
    obtain ⟨s,rfl⟩ := x.rowMap_onto b r g
    exact ⟨x.conjugate b s w,x.inner_conjugate b r h s w⟩

noncomputable abbrev innerMap (h : x.Contains b) : F.partPre (some b) →* x.core b r h :=
  (x.inner b r h).rangeRestrict

theorem innerMap_onto : Surjective (x.innerMap b r h) :=
  (x.inner b r h).rangeRestrict_surjective

theorem innerMap_conjugate (g : x.S) (w : F.partPre (some b)) :
    x.innerMap b r h (x.conjugate b g w) =
      MulAut.conjNormal (x.rowMap b r g) (x.innerMap b r h w) :=
  Subtype.ext (x.inner_conjugate b r h g w)

end GI.Faithful.Ordinary.Frame.RowSource
