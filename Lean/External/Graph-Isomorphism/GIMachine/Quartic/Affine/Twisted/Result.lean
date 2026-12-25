module

public import GIMachine.Quartic.Affine.Nonunit.Twist
public import GIMachine.Quartic.Affine.Twisted.Normalize
public import GIMachine.Quartic.Affine.Twisted.Scan

@[expose] public section

/-!
# Twisted nonunit construction

The exact output is computed by scanning positive exponents below the
field degree, testing a right inverse by linear elimination, and applying
the norm correction in the successful inverse branch.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination Twisted

set_option maxHeartbeats 600000 in
theorem twisted_of (ν : NormPreimage) : Twist := by
  intro α Γ p n e _ L B _ _ _ _ _ _ _ _ φ b c h g ht hm hp
  let d := fun a => Coordinates.fromBasis (b a)
  let z := fun a => answer (φ a) (d a) (c a)
  have hz : ∀ a, (z a).1 < e a ∧ GI.FiniteAlgebra.Nonunit.First (φ a) (z a).1 (z a).2 :=
    fun a => answer_spec (φ a) (d a) (c a) (hm a) (hp a)
  have hs : Num Γ (fun a => (z a).1) ∧ Word Γ (fun a => row (d a).tests (z a).2) :=
    search φ h g ht (g.size.sub (Num.const _ 1))
  have hw := h.rightInverse (fun a => (z a).2) hs.2
  apply by_result (cs := fun a => (d a).tests)
    (fun a => inverseTest (φ a) (d a) (c a)) hw
  · intro β f hm'
    apply (hs.2.reindex f).congr
    exact fun a => congrArg (row (d (f a)).tests)
      (missing (φ (f a)) (d (f a)) (c (f a)) (hm (f a)) (hp (f a)) (hm' a))
  · intro β f w hw' _
    choose hy eq using fun a =>
      found (φ (f a)) (d (f a)) (c (f a)) (hm (f a)) (hp (f a)) (w := w a) (hw' a)
    have hn := normalize_of (Γ := Γ.reindex f) (p := fun a => p (f a))
      (L := fun a => L (f a)) (B := fun a => B (f a))
      (fun a => φ (f a)) (h.reindex f) (g.reindex f) (ht.reindex f) ν
      (fun a => hm (f a)) (fun a => (z (f a)).1) (fun a => (z (f a)).2)
      (hs.1.reindex f) (hs.2.reindex f) (fun a => (hz (f a)).1) (fun a => (hz (f a)).2) hy
    exact hn.congr fun a => congrArg (row (d (f a)).tests) (eq a)

end GI.RAM.Quartic.Nonunit
