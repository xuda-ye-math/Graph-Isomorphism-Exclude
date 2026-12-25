module

public import GITheory.Auxiliary.Common.Recenter

@[expose] public section

/-!
# The two spans and their intersection

Any exact solution already lies in the two spans. After the
crossed history tests, each side can use the common intersection.
Neither conclusion presupposes equality of the two spans.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} (s : R.Supports A) (w : R.flip.Supports B)
    [Finite M] (C : Subalgebra F M)

scoped instance finiteOp {N : Type*} [Finite N] : Finite Nᵐᵒᵖ :=
  Finite.of_injective unop unop_injective

def other := (w.span C.op).unop

def meetSpans := s.span C ⊓ other w C

theorem other_le : other w C ≤ C := fun _ hx => w.span_le C.op hx

theorem meet_le : meetSpans s w C ≤ C := inf_le_left.trans (s.span_le _)

theorem in_other {q : Mˣ} {h : H} (hq : R.flip.Label B h (turn q)) (hc : q.val ∈ C) :
    q.val ∈ other w C :=
  w.unit C.op hq hc

theorem necessary {u : Mˣ} (hu : u.val ∈ C) :
    R.within A B C u = R.impose A B (other w C) (s.span C) u u u := by
  refine Set.Subset.antisymm ?_ (imposed_in (other_le _ _) (s.span_le _) hu hu)
  rintro z ⟨p,q,hp,hq,h₁,h₂,rfl⟩
  refine ⟨p,q,hp,hq,?_,?_,rfl⟩
  · dsimp only
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
    exact inverse_mem _ (in_other w C hq h₂)
  · dsimp only
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact inverse_mem _ (s.unit C hp h₁)

theorem intersection (u : Mˣ) :
    R.atPair A B (other w C) (s.span C) u = R.within A B (meetSpans s w C) u := by
  ext z
  constructor
  · rintro ⟨p,q,hp,hq,h₁,h₂,he⟩
    exact ⟨p,q,hp,hq,⟨s.unit C hp (other_le _ _ h₁),h₁⟩,
      ⟨h₂,in_other w C hq (s.span_le _ h₂)⟩,he⟩
  · rintro ⟨p,q,hp,hq,h₁,h₂,he⟩
    exact ⟨p,q,hp,hq,h₁.2,h₂.1,he⟩

theorem first_labels : s.labels (other w C) = s.labels (meetSpans s w C) := by
  ext p
  rw [s.labels_iff,s.labels_iff]
  exact ⟨fun h => ⟨h.1,s.unit C h.1 (other_le _ _ h.2),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem second_labels : w.labels (s.span C).op = w.labels (meetSpans s w C).op := by
  ext p
  rw [w.labels_iff,w.labels_iff]
  exact ⟨fun h => ⟨h.1,h.2,w.unit C.op h.1 (s.span_le _ h.2)⟩,fun h => ⟨h.1,h.2.1⟩⟩

end Regular

end GI.Auxiliary.Common
