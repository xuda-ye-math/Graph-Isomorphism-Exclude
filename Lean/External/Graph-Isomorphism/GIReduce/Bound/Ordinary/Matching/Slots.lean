module

public import GIReduce.Bound.Ordinary.Matching.Square
public import GIReduce.Bound.Ordinary.Perfect.Valid

@[expose] public section

/-!
# The top action on slots in a paired coset

Equal images modulo any subgroup of the frame kernel induce the
same permutation of slots. A single copy of this action therefore
suffices. Its logarithmic order is bounded by the initial top.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Tables GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)

def slots (F : Frame j) (hd : 5 ≤ d) : (j.single hd).Source →* Perm F.m :=
  F.slots.comp (Pair.base _)

def top : (j.single hd).Source × (j.single hd).Source →* Perm F.m :=
  (slots F hd).comp (MonoidHom.fst _ _)

theorem restricted : F.kernel ≤ F.slots.rangeRestrict.ker :=
  fun _ hg => Subtype.ext (show F.slots _ = 1 from F.trivial hg)

theorem slots_class : GammaHat d F.slots.range := by
  apply GammaHat.of_surjective
    (j.cover.descend F.slots.rangeRestrict (F.full.trans (restricted F))) _ j.classBound
  intro y
  obtain ⟨g,hg⟩ := F.slots.rangeRestrict_surjective y
  exact ⟨j.cover.project g,hg⟩

theorem slots_le : Nat.clog 2 (Nat.card F.slots.range) ≤ F.topLog := by
  let f := QuotientGroup.lift F.kernel F.slots.rangeRestrict (restricted F)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g,hg⟩ := F.slots.rangeRestrict_surjective y
    exact ⟨QuotientGroup.mk g,hg⟩
  exact Nat.clog_mono_right 2 (Nat.card_le_card_of_surjective f hs)

theorem top_le : (top F hd).range ≤ F.slots.range := by
  rintro _ ⟨g,rfl⟩
  exact ⟨Pair.base _ g.1,rfl⟩

theorem top_class : GammaHat d (top F hd).range :=
  GammaHat.of_injective (Subgroup.inclusion (top_le F hd)) (Subgroup.inclusion_injective _)
    (slots_class F)

theorem slots_agree (U : Slice (j.single hd).J) (hu : U.group ≤ F.kernel)
    {x y : (j.single hd).Source} (he : (j.single hd).quotient U x = (j.single hd).quotient U y) :
    slots F hd x = slots F hd y := by
  let q := (j.single hd).quotient U
  have hq : x*y⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show q x = q y from he,mul_inv_cancel]
  have hg := ((Wreath.map_kernel _ _).mp hq).1 ⟨0,(j.single hd).positive⟩
  rw [U.cover.ker_project] at hg
  have hh : x*y⁻¹ ∈ (slots F hd).ker := F.trivial (hu hg)
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at hh
  exact hh

end GI.Faithful.Ordinary.Matching
