module

public import GITheory.Position.Batches.Mixed.Action

@[expose] public section

/-!
# The layout on retained positions

A letter type is kept only if at least five positions of that type
remain. The cut already discarded all smaller remnants. Hence every
remaining position keeps its original letter status and local group.
-/

namespace GI.Position.Batches.Mixed.Layout

universe v
variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) (B : Finset X)

def shrink : Layout G (A.kept B) ι where
  color x := A.color x.val
  letter i := A.letter i && decide (5 ≤ (Finset.univ.filter fun x : A.kept B =>
      A.color x.val = i).card)
  locals := A.locals
  trivial i h := A.trivial i (Bool.and_eq_true_iff.mp h).1
  large _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem shrink_fiber (i : ι) :
    ((A.shrink B).fiber i).map (Function.Embedding.subtype _) = A.kept B ∩ A.fiber i := by
  ext x
  rw [Finset.mem_map,Finset.mem_inter,A.mem_fiber]
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ ⟨y.property,((A.shrink B).mem_fiber y i).mp hy⟩,
    fun ⟨h,e⟩ => ⟨⟨x,h⟩,((A.shrink B).mem_fiber _ _).mpr e,rfl⟩⟩

theorem shrink_letter (i : ι) :
    (A.shrink B).letter i ↔ A.letter i ∧ 5 ≤ (A.kept B ∩ A.fiber i).card := by
  rw [← A.shrink_fiber,Finset.card_map]
  exact Bool.and_eq_true_iff.trans (and_congr_right' (iff_of_eq decide_eq_true_eq))

theorem shrink_status (x : A.kept B) :
    (A.shrink B).letter ((A.shrink B).color x) ↔ A.letter (A.color x.val) := by
  rw [A.shrink_letter]
  change A.letter (A.color x.val) ∧ _ ↔ _
  apply and_iff_left_of_imp
  intro h
  exact (A.kept_letter B _ h).resolve_left (fun he =>
    Finset.ne_empty_of_mem (Finset.mem_inter.mpr
      ⟨x.property,(A.mem_fiber x.val (A.color x.val)).mpr rfl⟩) he)

theorem removed :
    Fintype.card (A.kept B) + B.card ≤ Fintype.card X := by
  rw [Fintype.card_coe,← Finset.card_union_of_disjoint (A.kept_disjoint B).symm]
  exact Finset.card_le_univ _

theorem decreases (hb : B.Nonempty) :
    Fintype.card (A.kept B) < Fintype.card X :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (Finset.card_pos.mpr hb)) (A.removed B)

theorem kept_local {t : ℕ} (hl : ∀ x, Nat.card (A.locals (A.color x)) ≤ 2^t)
    (x : A.kept B) :
    Nat.card ((A.shrink B).locals ((A.shrink B).color x)) ≤ 2^t :=
  hl x.val

end GI.Position.Batches.Mixed.Layout
