module

public import GIReduce.Bound.Height.Align.Raise

@[expose] public section

/-!
# Centralization of the residual discrepancy

The full terminal witness centralizes the leftover modulo the first
perfect part. This remains true on every subquotient of a normal
series, including series that mix the original slots diagonally.
-/

namespace GI.Faithful.Ordinary.Frame

open Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem lift_witness (i : Fin F.m) (k : F.kernel) (h : F.upperMap k i = 1) :
    (F.lift i k).val ∈ F.witnessSlice.group :=
  F.witnessSlice_eq.ge (mem_map_of_mem _
    (F.lift_family _ i k ((QuotientGroup.eq_one_iff _).mp h)))

theorem leftover_commute (a : F.kernel) (ha : a.val ∈ F.witnessSlice.group)
    (x : j.cover.group) (hx : x ∈ F.leftover.group) :
    let p := (F.partSlice (some false)).pairMap
    p x * p a.val = p a.val * p x := by
  let p : j.cover.group →* (F.partSlice (some false)).cover.denote :=
    (F.partSlice (some false)).pairMap
  obtain ⟨t,ht,y,hy,he⟩ := mem_sup_of_normal_right.mp (F.leftover_sum.ge ha)
  have hm := (F.marked_iff true x).mp (F.leftover_le hx) t ht
  have hxt : p x * p t = p t * p x := by
    have h : p (x*(show j.cover.group from t)*x⁻¹) = p t :=
      congrArg (lower _ F.leftover_full) hm
    erw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at h
    exact h
  have hxy : p x * p y = p y * p x :=
    congrArg Subtype.val (isMulCommutative_iff.mp F.leftover_abelian
      ⟨_,Subgroup.mem_map_of_mem _ hx⟩ ⟨_,Subgroup.mem_map_of_mem _ hy⟩)
  change p x * p a.val = p a.val * p x
  have he' : p a.val = p t * p y := (congrArg p he.symm).trans (map_mul _ _ _)
  rw [he',← mul_assoc,hxt,mul_assoc,hxy,mul_assoc]

theorem leftover_central (a : F.kernel) (ha : a.val ∈ F.witnessSlice.group)
    (x : j.cover.group) (hx : x ∈ F.leftover.group) :
    a.val⁻¹ * x * a.val * x⁻¹ ∈ (F.partSlice (some false)).group := by
  let p : j.cover.group →* (F.partSlice (some false)).cover.denote :=
    (F.partSlice (some false)).pairMap
  have he : p x * p a.val = p a.val * p x := F.leftover_commute a ha x hx
  apply (F.partSlice (some false)).pairMap_ker.le
  change p (a.val⁻¹ * x * a.val * x⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc (p a.val)⁻¹,he,inv_mul_cancel_left,
    mul_inv_cancel]

end GI.Faithful.Ordinary.Frame
