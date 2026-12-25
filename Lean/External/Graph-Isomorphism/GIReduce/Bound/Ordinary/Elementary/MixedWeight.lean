module

public import GIReduce.Bound.Ordinary.Elementary.SlotWeight
public import GIReduce.Vector.Recursion.Transport

@[expose] public section

/-!
# Weight of an actual mixed node

Letters have trivial local groups. Assign the other positions
injectively to original slots, using only the fact that each listed
local group is a section of its slot's automorphism group.
-/

namespace GI.Position.Batches.Mixed

open GI.Selection GI.Primitive

variable {G X I : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]

namespace Layout

variable (A : Layout G X ι)

abbrev LetterRow := {x : X // A.letter (A.color x) = true}
abbrev LocalRow := {x : X // ¬ A.letter (A.color x) = true}

structure Assignment (T : I → Type) [∀ i, Group (T i)] where
  slot : A.LocalRow ↪ I
  source : ∀ x : A.LocalRow, IsSection (MulAut (T (slot x))) (A.locals (A.color x.val))

end Layout

namespace Node

universe u v w

variable {G I P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G]
    [DecidableEq ι] [Field F] (N : Node.{u} G ι P F t)
    {T : I → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (A : N.A.Assignment T)

theorem letter_one (x : N.A.LetterRow) :
    height (N.width N.localWidths x.val) = 1 := by
  rw [width,localWidths,N.A.trivial _ x.property,Subgroup.card_bot]
  decide

include A in
theorem local_le (x : N.A.LocalRow) :
    N.width N.localWidths x.val ≤ GI.Vector.Source.width (T (A.slot x)) := by
  obtain ⟨K,f,hf⟩ := A.source x
  have h := (Nat.card_le_card_of_surjective f hf).trans K.card_le_card_group
  exact max_le_max le_rfl (Nat.clog_mono_right _ h)

variable [Fintype I]

include A in
theorem omega_le :
    Vector.omegaWeight N ≤ Fintype.card N.A.LetterRow +
      omegaSum (fun i => GI.Vector.Source.width (T i)) := by
  classical
  rw [Vector.omegaWeight,omegaSum,← Fintype.sum_subtype_add_sum_subtype
    (fun x => N.A.letter (N.A.color x) = true)]
  apply Nat.add_le_add
  · rw [Finset.sum_const_nat (m := 1) (fun x _ => N.letter_one x),Finset.card_univ,mul_one]
  exact Finset.sum_le_sum_of_injOn A.slot A.slot.injective.injOn (Finset.subset_univ _)
    (fun x _ => Nat.add_le_add_right (Nat.log_mono_right (N.local_le A x)) _)
    (fun _ _ _ => Nat.zero_le _)

end Node
end GI.Position.Batches.Mixed
