module

public import GIReduce.Bound.Height.Pair.Laws

@[expose] public section

/-!
# Conjugation and pointwise fixing in the paired action

A factor on one copy transforms by the corresponding original
coordinate. The unused coordinate contributes only the identity.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)

theorem both_conjugate (g : F.PairedGroup) (k l : F.pairedKernel)
    (hl : l.val = g*k.val*g⁻¹) (i : F.Both) :
    F.bothFactor B h (F.bothSlots g i) l =
      (F.pairedCover B h.inside).project g * F.bothFactor B h i k *
      ((F.pairedCover B h.inside).project g)⁻¹ := by
  apply F.readQuotient_injective B h.inside
  rw [map_mul,map_mul,map_inv,F.readQuotient_project]
  cases i with
  | inl a =>
    have he := congrArg F.readLeft hl
    rw [map_mul,map_mul,map_inv] at he
    change F.readQuotient B h.inside
      (F.bothFactor B h (.inl (F.occupiedSlots (F.readLeft g) a)) l) = _
    rw [F.bothFactor_left,F.bothFactor_left]
    exact Prod.ext ((F.upperFrame B h).conjugate (F.readLeft g)
      (F.kernelPair k).1 (F.kernelPair l).1 he a.val)
      (show 1 = B.cover.project (F.readRight g) * 1 *
        (B.cover.project (F.readRight g))⁻¹ by rw [mul_one,mul_inv_cancel])
  | inr a =>
    have he := congrArg F.readRight hl
    rw [map_mul,map_mul,map_inv] at he
    change F.readQuotient B h.inside
      (F.bothFactor B h (.inr (F.occupiedSlots (F.readRight g) a)) l) = _
    rw [F.bothFactor_right,F.bothFactor_right]
    exact Prod.ext (show 1 = B.cover.project (F.readLeft g) * 1 *
        (B.cover.project (F.readLeft g))⁻¹ by rw [mul_one,mul_inv_cancel])
      ((F.upperFrame B h).conjugate (F.readRight g) (F.kernelPair k).2 (F.kernelPair l).2 he a.val)

theorem both_pointwise (i : F.Both) (k : F.pairedKernel)
    (hf : ∀ y, F.pairedOwner y = F.numbering i → k.val.val y = y) :
    F.bothFactor B h i k = 1 := by
  apply F.readQuotient_injective B h.inside
  rw [map_one]
  cases i with
  | inl a =>
    rw [F.bothFactor_left]
    refine Prod.ext ((F.upperFrame B h).pointwise a.val (F.kernelPair k).1 ?_) rfl
    intro y hy
    have hp := hf (finSumFinEquiv (.inl y)) (by
      rw [F.paired_owner]
      exact congrArg (F.numbering ∘ Sum.inl) (Subtype.ext hy))
    rw [F.paired_apply] at hp
    exact Sum.inl.inj (finSumFinEquiv.injective hp)
  | inr a =>
    rw [F.bothFactor_right]
    refine Prod.ext rfl ((F.upperFrame B h).pointwise a.val (F.kernelPair k).2 ?_)
    intro y hy
    have hp := hf (finSumFinEquiv (.inr y)) (by
      rw [F.paired_owner]
      exact congrArg (F.numbering ∘ Sum.inr) (Subtype.ext hy))
    rw [F.paired_apply] at hp
    exact Sum.inr.inj (finSumFinEquiv.injective hp)

end GI.Faithful.Ordinary.Frame

