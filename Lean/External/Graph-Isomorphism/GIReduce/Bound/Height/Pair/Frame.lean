module

public import GIReduce.Bound.Height.Pair.Conjugate

@[expose] public section

/-!
# The paired upper frame on the numbered permutation domain

The algorithm keeps every occupied slot on each side and deletes
empty slots. It respects the original top quotient and propagates
a strict bound on the number of points per recursive call.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)
    (z : GeneratorCoset F.Fiber)

theorem numbering_slot (g : F.PairedGroup) (i : Fin F.pairedCount) :
    F.numbering.symm (F.pairedSlots g i) = F.bothSlots g (F.numbering.symm i) := by
  apply F.numbering.injective
  rw [F.numbering.apply_symm_apply,← F.paired_slot,F.numbering.apply_symm_apply]

def pairedFrame (h : F.Bundled B) (z : GeneratorCoset F.Fiber) :
    Frame (F.pairedRequest B h.full h.inside z) where
  kernel := F.pairedKernel
  normal := F.pairedKernel_normal
  full := F.paired_full B h.inside
  generators := F.pairedGenerators
  generated := F.paired_generated
  short := F.paired_length.trans (Nat.pow_le_pow_left
    (F.pairedRequest B h.full h.inside z).degree_le_measure 2)
  degree := F.degree
  degree_le := F.degree_le.trans (Nat.le_add_right _ _)
  top := F.pairedTop
  via := F.paired_via
  m := F.pairedCount
  count := F.paired_count.trans (Nat.le_succ _)
  owner := F.pairedOwner
  slots := F.pairedSlots
  equivariant := F.paired_equivariant
  trivial := F.paired_trivial
  factor i := F.bothFactor B h (F.numbering.symm i)
  lift i := F.bothLift (F.numbering.symm i)
  value _ _ := rfl
  same i := F.both_same B h (F.numbering.symm i)
  different _ _ he := F.both_different B h _ _ (F.numbering.symm.injective.ne he)
  separate k := by
    refine Iff.trans ?_ (F.both_separate B h k)
    refine ⟨fun ht i => ?_,fun ht a => ht (F.numbering.symm a)⟩
    obtain ⟨a,rfl⟩ := F.numbering.symm.surjective i
    exact ht a
  conjugate g k l hl i := by
    change F.bothFactor B h (F.numbering.symm (F.pairedSlots g i)) l = _
    rw [F.numbering_slot g i]
    exact F.both_conjugate B h g k l hl _
  pointwise a k hk := F.both_pointwise B h _ k (fun y he =>
    hk y (he.trans (F.numbering.apply_symm_apply a)))

theorem paired_top : (F.pairedFrame B h z).topLog = F.topLog :=
  congrArg (Nat.clog 2) (Nat.card_congr F.pairedTopEquiv.toEquiv)

theorem paired_slots : (F.pairedFrame B h z).m = 2*F.occupied.card := (two_mul _).symm

theorem paired_slots_onto : Function.Surjective (F.pairedFrame B h z).owner := by
  change Function.Surjective F.pairedOwner
  intro i
  obtain ⟨a,rfl⟩ := F.numbering.surjective i
  cases a with
  | inl a =>
    obtain ⟨x,rfl⟩ := F.position_onto a
    exact ⟨_,F.paired_owner (.inl x)⟩
  | inr a =>
    obtain ⟨x,rfl⟩ := F.position_onto a
    exact ⟨_,F.paired_owner (.inr x)⟩

end GI.Faithful.Ordinary.Frame


