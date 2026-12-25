module

public import GITheory.Auxiliary.SingleExponential.Operators.Question
public import GITheory.Auxiliary.Projection.Preserve

@[expose] public section

/-!
# A one-sided cyclic-space comparison

Enlarge the left coefficient algebra by an omitted group of labels.
An actual solution still passes after replacing the left unit by any
unit of that algebra. The remaining right coefficient kernel can be
tested on a single vector, even for singular coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection

structure Probe (P : Anchor B V) where
  E : Subalgebra K (RowEnd K V)
  left : ∀ b, P.pre b ∈ E
  commute : ∀ a, ∀ b ∈ E, P.post a * b = b * P.post a
  stable : ∀ g, ∀ {x y}, x ∈ space E y → P.ρ.act g x ∈ space E (P.ρ.act g y)

namespace Probe

variable {P} (T : Probe P) {x y : V}

theorem right (a : C) (h : x ∈ space T.E y) :
    P.right x a ∈ space T.E (P.right y a) := by
  obtain ⟨b,hb,rfl⟩ := mem.mp h
  exact mem.mpr ⟨b,hb,congrArg (fun f : RowEnd K V => f.unop y) (T.commute a b hb)⟩

theorem move (g : G) (s : Cˣ) (h : x ∈ space T.E y) :
    P.byRight g s x ∈ space T.E (P.byRight g s y) :=
  T.stable g (T.right _ h)

theorem move_iff (g : G) (s : Cˣ) :
    P.byRight g s x ∈ space T.E (P.byRight g s y) ↔ x ∈ space T.E y := by
  refine ⟨fun h => ?_,T.move g s⟩
  simpa only [P.byRight_mul,B.undo,mul_inv_cancel,P.byRight_one] using
    T.move g⁻¹ (B.inverse g s) h

theorem congr (g : G) (s : Cˣ) (h : space T.E x = space T.E y) :
    space T.E (P.byRight g s x) = space T.E (P.byRight g s y) :=
  le_antisymm (space_le (T.move g s (h.le (gen _ _))))
    (space_le (T.move g s (h.ge (gen _ _))))

theorem necessary (g : G) (s : Cˣ) (x : V) :
    space T.E (P.byRight g s x) = space T.E (P.move g s x) := by
  apply le_antisymm <;> apply space_le <;> apply T.stable
  · exact mem.mpr ⟨_,T.left (op s.val),by
      change P.left (P.left (P.right x s.val) (s⁻¹).val) s.val = _
      rw [← P.left_mul,Units.mul_inv,P.left_one]⟩
  exact mem.mpr ⟨_,T.left (op (s⁻¹).val),rfl⟩

def algebra (x : V) := (preserve (space T.E x)).comap P.post

theorem mem_algebra (a : C) : a ∈ T.algebra x ↔ P.right x a ∈ space T.E x :=
  ⟨fun h => acts (show P.post a ∈ preserve (space T.E x) from h) (gen _ _),
   fun h _ hy => space_le h (T.right a hy)⟩

theorem contains (x : V) : P.centralizer x ≤ T.algebra x := by
  intro a ha
  rw [mem_algebra,show P.right x a = P.left x a from ha]
  exact mem.mpr ⟨_,T.left (op a),rfl⟩

theorem normal {g : G} {s : Cˣ} (h : space T.E (P.byRight g s x) = space T.E y)
    (a : C) : a ∈ T.algebra x ↔ B.carry g s a ∈ T.algebra y := by
  have eq : T.algebra y = T.algebra (P.byRight g s x) :=
    congrArg (fun U => (preserve U).comap P.post) h.symm
  rw [eq,T.mem_algebra,T.mem_algebra,← T.move_iff g s,Anchor.byRight,Anchor.byRight,
    Coefficients.carry,← P.act_right,← P.right_mul,← P.right_mul,← mul_assoc,
    Units.mul_inv_cancel_left]

variable [Finite C]

theorem identity (x : V) (s : Cˣ) :
    space T.E (P.byRight 1 s x) = space T.E x ↔ s.val ∈ T.algebra x := by
  rw [Anchor.byRight,P.ρ.act_one]
  constructor
  · exact fun h => (T.mem_algebra _).mpr (h.le (gen _ _))
  intro h
  have hi := (T.mem_algebra _).mp (inverse_mem _ h)
  refine le_antisymm (space_le ((T.mem_algebra _).mp h)) (space_le ?_)
  simpa only [← P.right_mul,Units.inv_mul,P.right_one] using T.right s.val hi

def question : Question P where
  test x y g s := space T.E (P.byRight g s x) = space T.E y
  D := T.algebra
  retain {x y g s} h := h ▸ T.necessary g s x
  singular := T.contains
  at_one := T.identity
  times {x y z g h s t} u v := by rw [← P.byRight_mul,T.congr h t u,v]
  inverse {x y g s} h := by
    simpa only [P.byRight_mul,B.undo,mul_inv_cancel,P.byRight_one] using
      (T.congr g⁻¹ (B.inverse g s) h).symm
  normal := T.normal

theorem orbit_mem {g : G} {s : Cˣ} (h : T.question.test x x g s) (full : T.algebra x = ⊤) :
    P.ρ.act g x ∈ space T.E x := by
  have ok : space T.E (P.byRight g 1 x) = space T.E x :=
    (T.question.ratio (s := 1) h).mpr (show _ ∈ T.algebra x by rw [full]; trivial)
  rw [Anchor.byRight,Units.val_one,P.right_one] at ok
  exact ok.le (gen _ _)

theorem units [Module.Finite K V] (x y : V) (g : G) (s : Cˣ) :
    T.question.test x y g s ↔ ∃ u : T.Eˣ, push (P.byRight g s x) (extend u) = y :=
  unit_test

end Probe
end GI.Auxiliary.SingleExponential.Operators
