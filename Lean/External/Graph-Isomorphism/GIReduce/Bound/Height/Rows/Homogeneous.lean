module

public import GIReduce.Bound.Height.Rows.Identify
public import GIReduce.Bound.Height.Rows.Inner
public import GITheory.Group.Height.Proper.Minimal

@[expose] public section

/-!
# The normal direct power inside the actual permutation image

The computed readings on lifts descend through the inner permutation
image. They give the homogeneous row interface. Its inner subgroup
is the unique minimal normal subgroup of the full local image.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b) (h : x.Contains b)

theorem innerMap_le (a : x.Orbit b r) :
    (x.innerMap b r h).ker ≤ (x.read b r a).ker := by
  intro w hw
  apply MonoidHom.mem_ker.mpr
  apply (x.read_one b r a w).mpr
  exact (x.inner_iff b r h w).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hw)) a

noncomputable def coordinate (a : x.Orbit b r) : x.core b r h →* x.T b r :=
  (Simple.descend _ (x.innerMap_onto b r h) _ (x.innerMap_le b r h a)).choose

theorem coordinate_apply (a : x.Orbit b r) (w : F.partPre (some b)) :
    x.coordinate b r h a (x.innerMap b r h w) = x.read b r a w :=
  (Simple.descend _ (x.innerMap_onto b r h) _ (x.innerMap_le b r h a)).choose_spec w

theorem coordinate_one (a : x.Orbit b r) (w : F.partPre (some b)) :
    x.coordinate b r h a (x.innerMap b r h w) = 1 ↔ F.activeMap b a.val w = 1 := by
  rw [x.coordinate_apply,x.read_one]

theorem coordinate_onto (a : x.Orbit b r) : Surjective (x.coordinate b r h a) := by
  intro t
  obtain ⟨w,rfl⟩ := x.read_onto b r a t
  exact ⟨x.innerMap b r h w,x.coordinate_apply b r h a w⟩

theorem coordinate_separate (y : x.core b r h) (hy : ∀ a, x.coordinate b r h a y = 1) :
    y = 1 := by
  obtain ⟨w,rfl⟩ := x.innerMap_onto b r h y
  exact Subtype.ext ((x.inner_iff b r h w).mpr fun a => (x.coordinate_one b r h a w).mp (hy a))

theorem coordinate_distinct : Injective (fun a => (x.coordinate b r h a).ker) := by
  intro a c he
  apply x.read_distinct b r
  ext w
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← x.coordinate_apply b r h,← x.coordinate_apply b r h]
  exact SetLike.ext_iff.mp he (x.innerMap b r h w)

theorem coordinate_moves (g : x.S) (a c : x.Orbit b r)
    (he : F.activeSlots b g.val.val a.val = c.val) (w : x.core b r h) :
    x.coordinate b r h c (MulAut.conjNormal (x.rowMap b r g) w) = 1 ↔
      x.coordinate b r h a w = 1 := by
  obtain ⟨v,rfl⟩ := x.innerMap_onto b r h w
  rw [← x.innerMap_conjugate,x.coordinate_one,x.coordinate_one,← he]
  exact F.axisIso_ker g.val.val a.val.val v.val

theorem homogeneous : Proper.Row (x.coordinate b r h) where
  onto := x.coordinate_onto b r h
  separate := x.coordinate_separate b r h
  distinct := x.coordinate_distinct b r h
  transitive a c := by
    obtain ⟨g,hg⟩ := (x.same_row b a.val c.val).mp (a.property.trans c.property.symm)
    exact ⟨x.rowMap b r g,x.coordinate_moves b r h g a c hg⟩

noncomputable def power : x.core b r h ≃* (x.Orbit b r → x.T b r) :=
  (x.homogeneous b r h).equiv

theorem power_apply (a : x.Orbit b r) (w : F.partPre (some b)) :
    x.power b r h (x.innerMap b r h w) a = x.read b r a w :=
  x.coordinate_apply b r h a w

theorem core_minimal : MinimalNormal (x.core b r h) := (x.homogeneous b r h).minimal

theorem core_unique (N : Subgroup (x.P b r)) [N.Normal] (hn : MinimalNormal N) :
    x.core b r h = N :=
  (x.homogeneous b r h).unique (x.core_centralizer b r h) N hn

theorem core_le (N : Subgroup (x.P b r)) [N.Normal] (hn : N ≠ ⊥) :
    x.core b r h ≤ N :=
  (x.homogeneous b r h).contains (x.core_centralizer b r h) N hn

end GI.Faithful.Ordinary.Frame.RowSource
