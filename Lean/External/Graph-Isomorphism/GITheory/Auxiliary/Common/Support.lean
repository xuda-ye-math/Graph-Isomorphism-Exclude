module

public import GITheory.Auxiliary.Common.Membership

@[expose] public section

/-!
# Physical pairs on the common space

The point test works even for a nonunit coefficient. For a pair its
image is necessarily a unit. No injectivity assumption on the map
from pairs to physical matrices is used.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

structure Supports : Prop where
  cross : Cross A.operators R.E
  generate : generated A.operators R.read.range = R.D

def Rel (t : A.Pair) (p : Mˣ) := push R.x (A.matrix t) = R.read p.val

def Label (g : G) (p : Mˣ) := ∃ u : A.coeffˣ, R.Rel A (g,u) p

theorem history_iff (C : Subalgebra F M) (d : Mˣ) (g : G) :
    g ∈ R.history C d A ↔ ∃ p, R.Label A g p ∧ (p*d⁻¹).val ∈ C := by
  constructor
  · rintro ⟨u,p,he,hp⟩
    exact ⟨p,⟨u,he⟩,hp⟩
  · rintro ⟨p,⟨u,he⟩,hp⟩
    exact ⟨u,p,he,hp⟩

theorem unique {t : A.Pair} {p q : Mˣ} (ha : R.Rel A t p) (hb : R.Rel A t q) : p = q :=
  Units.ext (R.faithful (ha.symm.trans hb))

namespace Supports

variable {R A} (s : R.Supports A)

include s in
theorem point {a : RowEnd F V} (ha : a ∈ A.operators) :
    a ∈ preserve R.read.range ↔ a.unop R.x ∈ R.read.range := by
  rw [R.range_E]
  exact ⟨fun h => acts h (gen _ _), fun h => (s.cross.detect _).detect a ha h⟩

include s in
theorem criterion {a : RowEnd F V} (ha : a ∈ A.operators) :
    a ∈ R.D ↔ a.unop R.x ∈ R.read.range := by
  rw [← s.generate,← s.point ha]
  exact ⟨fun h => preserves h,mem_generated ha⟩

variable [Finite (RowEnd F V)]

include s in
theorem allowed_iff (t : A.Pair) : t ∈ A.allowed R.read.range ↔ ∃ p, R.Rel A t p := by
  change (A.matrix t).val ∈ preserve R.read.range ↔ _
  rw [s.point (A.mat_mem _)]
  constructor
  · intro h
    let a := restrictUnit R.D (A.matrix t) ((s.criterion (A.mat_mem _)).mpr h)
    exact ⟨Units.map R.right.toMonoidHom a,(R.at_x a.val).symm⟩
  · rintro ⟨p,hp⟩
    exact ⟨p.val,hp.symm⟩

omit [Finite (RowEnd F V)] in
include s in
theorem multiply {t : A.Pair} {p : Mˣ} (hp : R.Rel A t p) (z : M) :
    push (R.read z) (A.matrix t) = R.read (z*p.val) := by
  have hm := (s.criterion (A.mat_mem t)).mpr ⟨p.val,hp.symm⟩
  let a : R.D := ⟨_,hm⟩
  have he : R.right a = p.val := R.faithful ((R.at_x a).trans hp)
  rw [← he,R.mul_right]
  rfl

end Supports

end Regular

end GI.Auxiliary.Common
