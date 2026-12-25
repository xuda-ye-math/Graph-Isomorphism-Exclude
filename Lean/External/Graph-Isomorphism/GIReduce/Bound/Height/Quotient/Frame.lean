module

public import GIReduce.Bound.Height.Quotient.Parts

@[expose] public section

/-!
# The first upper call

The quotient question has the original degree, kernel, top and
slot action. Its projected kernel height strictly decreases when
the full witness is used and the old kernel image is nontrivial.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)

def upperFrame (h : F.Bundled B) : Frame (B.upperRequest h.full) where
  kernel := F.kernel
  normal := F.normal
  full := h.inside
  generators := j.base.domain.reduce F.generators
  generated := (j.base.domain.reduce_eq _).trans F.generated
  short := by
    have ht := j.base.domain.reduce_bound F.generators
    rw [Fintype.card_fin] at ht
    exact ht.trans (Nat.pow_le_pow_left (B.upperRequest h.full).degree_le_measure 2)
  degree := F.degree
  degree_le := F.degree_le
  top := F.top
  via := F.via
  m := F.m
  count := F.count
  owner := F.owner
  slots := F.slots
  equivariant := F.equivariant
  trivial := F.trivial
  factor := F.descended B h
  lift := F.lift
  value := F.descended_value B h
  same a k := congrArg (lower B h.full) (F.same a k)
  different a b hab k := (congrArg (lower B h.full) (F.different a b hab k)).trans (map_one _)
  separate := F.descended_separate B h
  conjugate g k l hl a := by
    have he := congrArg (lower B h.full) (F.conjugate g k l hl a)
    rw [map_mul,map_mul,map_inv] at he
    exact he
  pointwise a k hk := (congrArg (lower B h.full) (F.pointwise a k hk)).trans (map_one _)

theorem upper_top : (F.upperFrame B h).topLog = F.topLog := rfl

theorem upper_local (i : Fin F.m) :
    (F.upperFrame B h).localLog i ≤ F.localLog i := by
  apply Nat.clog_mono_right
  exact Nat.card_le_card_of_surjective ((lower B h.full).subgroupMap (F.Part i))
    ((lower B h.full).subgroupMap_surjective _)
    |>.trans' (by rw [← MonoidHom.range_comp]; exact le_rfl)

noncomputable abbrev direct := F.upperFrame F.witnessSlice F.bundled_witness

noncomputable def directEquiv :
    (F.kernel ⧸ F.witnessOnKernel) ≃* F.direct.project.range :=
  let f : F.kernel →* F.witnessSlice.cover.denote :=
    F.witnessSlice.cover.project.comp F.kernel.subtype
  have he : F.witnessOnKernel = f.ker := by
    exact congrArg (fun N => Subgroup.subgroupOf N F.kernel)
      F.witnessSlice.cover.ker_project.symm
  (QuotientGroup.quotientMulEquivOfEq he).trans (QuotientGroup.quotientKerEquivRange f)

theorem direct_height : F.direct.kernelHeight ≤ F.kernelHeight - 1 := by
  rw [F.direct.kernelHeight_eq,← height.congr F.directEquiv]
  exact F.upper_bound

theorem direct_drop (h : j.cover.denominator < F.kernel) :
    F.direct.kernelHeight < F.kernelHeight :=
  F.direct_height.trans_lt (Nat.sub_lt (F.kernelHeight_pos h) Nat.one_pos)

end GI.Faithful.Ordinary.Frame

