module

public import Isomorphism.First.Alternative.Register.Frame
public import GIReduce.Bound.Height.Second.Copy

@[expose] public section

/-!
# Coordinate restrictions on upper and doubled frames

An upper frame uses the original owner and lift. On the two-copy
frame the selected side acts on one occupied coordinate, and the
other side acts trivially.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM.FrameTable GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d} {F : Frame j} (hp : Pointwise F)
    (B : Slice j.base) (h : F.Bundled B) (z : GeneratorCoset F.Fiber)

include hp

theorem upper_pointwise : Pointwise (F.upperFrame B h) := hp

private theorem clip_both (a : F.Both) (g : F.pairedKernel) :
    Clips F.pairedOwner (F.numbering a) g.val.val (F.bothLift a g).val.val := by
  intro y
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := j.degree) (n := j.degree)).surjective y
  rw [F.paired_owner,F.paired_apply,F.paired_apply]
  simp only [F.numbering.injective.eq_iff]
  change finSumFinEquiv (Sum.map
      (F.kernelPair (F.bothLift a g)).1.val.val (F.kernelPair (F.bothLift a g)).2.val.val u) =
    if Sum.map F.position F.position u = a then
      finSumFinEquiv (Sum.map (F.kernelPair g).1.val.val (F.kernelPair g).2.val.val u)
    else finSumFinEquiv u
  cases a with
  | inl a =>
    rw [F.bothLift_left]
    cases u with
    | inl x =>
      change finSumFinEquiv (.inl ((F.lift a (F.kernelPair g).1).val.val x)) =
        if Sum.inl (β := ↥F.occupied) (F.position x) = Sum.inl a then
          finSumFinEquiv (.inl ((F.kernelPair g).1.val.val x)) else finSumFinEquiv (.inl x)
      rw [hp a (F.kernelPair g).1 x]
      simp only [Sum.inl.injEq,Subtype.ext_iff]
      change _ = if F.owner x = a.val then _ else _
      split <;> rfl
    | inr x =>
      rw [ite_eq_right (by simp)]
      rfl
  | inr a =>
    rw [F.bothLift_right]
    cases u with
    | inl x =>
      rw [ite_eq_right (by simp)]
      rfl
    | inr x =>
      change finSumFinEquiv (.inr ((F.lift a (F.kernelPair g).2).val.val x)) =
        if Sum.inr (α := ↥F.occupied) (F.position x) = Sum.inr a then
          finSumFinEquiv (.inr ((F.kernelPair g).2.val.val x)) else finSumFinEquiv (.inr x)
      rw [hp a (F.kernelPair g).2 x]
      simp only [Sum.inr.injEq,Subtype.ext_iff]
      change _ = if F.owner x = a.val then _ else _
      split <;> rfl

theorem paired_pointwise : Pointwise (F.pairedFrame B h z) := by
  change ∀ a g, Clips F.pairedOwner a g.val.val (F.bothLift (F.numbering.symm a) g).val.val
  intro a g
  have hc := clip_both hp (F.numbering.symm a) g
  rw [F.numbering.apply_symm_apply] at hc
  exact hc

theorem original_pointwise : Pointwise (F.originalFrame z) :=
  paired_pointwise hp (Slice.start j.base) F.bundled_start z

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
