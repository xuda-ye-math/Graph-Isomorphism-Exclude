module

public import GIReduce.Bound.Height.Pair.Projection

@[expose] public section

/-!
# Independent coordinates for each side of the pair
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)

theorem bothFactor_left (i : F.occupied) (k : F.pairedKernel) :
    F.readQuotient B h.inside (F.bothFactor B h (.inl i) k) =
      (F.descended B h i (F.kernelPair k).1,1) :=
  F.readQuotient_factor B h _ _

theorem bothFactor_right (i : F.occupied) (k : F.pairedKernel) :
    F.readQuotient B h.inside (F.bothFactor B h (.inr i) k) =
      (1,F.descended B h i (F.kernelPair k).2) :=
  F.readQuotient_factor B h _ _

theorem both_same (a : F.Both) (k : F.pairedKernel) :
    F.bothFactor B h a (F.bothLift a k) = F.bothFactor B h a k := by
  apply F.readQuotient_injective B h.inside
  cases a with
  | inl i =>
    rw [F.bothFactor_left,F.bothFactor_left,F.bothLift_left]
    exact Prod.ext (congrArg (lower B h.full) (F.same i _)) rfl
  | inr i =>
    rw [F.bothFactor_right,F.bothFactor_right,F.bothLift_right]
    exact Prod.ext rfl (congrArg (lower B h.full) (F.same i _))

theorem both_different (a b : F.Both) (hab : a ≠ b) (k : F.pairedKernel) :
    F.bothFactor B h b (F.bothLift a k) = 1 := by
  apply F.readQuotient_injective B h.inside
  rw [map_one]
  cases a with
  | inl i =>
    cases b with
    | inl l =>
      rw [F.bothFactor_left,F.bothLift_left]
      have he := F.different i l (fun e => hab (congrArg Sum.inl (Subtype.ext e))) (F.kernelPair k).1
      exact Prod.ext ((congrArg (lower B h.full) he).trans (map_one _)) rfl
    | inr l =>
      rw [F.bothFactor_right,F.bothLift_left]
      exact Prod.ext rfl (map_one _)
  | inr i =>
    cases b with
    | inl l =>
      rw [F.bothFactor_left,F.bothLift_right]
      exact Prod.ext (map_one _) rfl
    | inr l =>
      rw [F.bothFactor_right,F.bothLift_right]
      have he := F.different i l (fun e => hab (congrArg Sum.inr (Subtype.ext e))) (F.kernelPair k).2
      exact Prod.ext rfl ((congrArg (lower B h.full) he).trans (map_one _))

theorem both_separate (k : F.pairedKernel) :
    (∀ i, F.bothFactor B h i k = 1) ↔ (F.pairedCover B h.inside).project k.val = 1 := by
  rw [← map_eq_one_iff _ (F.readQuotient_injective B h.inside),F.readQuotient_kernel]
  constructor
  · intro ht
    apply Prod.ext
    · apply (F.occupied_separate B h _).mp
      intro i
      have he := F.bothFactor_left B h i k
      rw [ht,map_one] at he
      exact congrArg Prod.fst he.symm
    · apply (F.occupied_separate B h _).mp
      intro i
      have he := F.bothFactor_right B h i k
      rw [ht,map_one] at he
      exact congrArg Prod.snd he.symm
  intro he i
  apply F.readQuotient_injective B h.inside
  rw [map_one]
  cases i with
  | inl a =>
    rw [F.bothFactor_left]
    exact Prod.ext ((F.occupied_separate B h _).mpr (congrArg Prod.fst he) a) rfl
  | inr a =>
    rw [F.bothFactor_right]
    exact Prod.ext rfl ((F.occupied_separate B h _).mpr (congrArg Prod.snd he) a)

end GI.Faithful.Ordinary.Frame
