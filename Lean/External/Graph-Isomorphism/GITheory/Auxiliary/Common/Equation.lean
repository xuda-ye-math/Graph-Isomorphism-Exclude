module

public import GITheory.Auxiliary.Common.Support

@[expose] public section

/-!
# The order of multiplication in the common equation

Read the second unit in the opposite algebra. Executing the first
matrix and then the second yields the product in reverse order.
The two permutation labels remain in their original order.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

def equation (u : Mˣ) : Set (G × H) :=
  {z | ∃ p q : Mˣ, R.Label A z.1 p ∧ R.flip.Label B z.2 (turn q) ∧ q*p = u}

def restricted (u : Mˣ) [Finite (RowEnd F V)] : Set (G × H) :=
  {z | ∃ (a : A.coeffˣ) (b : B.coeffˣ),
    (z.1,a) ∈ A.allowed R.read.range ∧ (z.2,b) ∈ B.allowed R.read.range ∧
    push (push R.x (A.matrix (z.1,a))) (B.matrix (z.2,b)) = R.read u.val}

variable {R A B}

theorem reverse (t : R.flip.Supports B)
    {p q : Mˣ} {a : A.Pair} {b : B.Pair} (hp : R.Rel A a p)
    (hq : R.flip.Rel B b (turn q)) :
    push (push R.x (A.matrix a)) (B.matrix b) = R.read (q*p).val := by
  rw [show push R.x (A.matrix a) = _ from hp]
  exact t.multiply hq (op p.val)

theorem restricted_eq [Finite (RowEnd F V)] (s : R.Supports A) (t : R.flip.Supports B)
    (u : Mˣ) : R.restricted A B u = R.equation A B u := by
  ext ⟨g,h⟩
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    obtain ⟨p,hp⟩ := (s.allowed_iff _).mp ha
    rw [← R.flip_range] at hb
    obtain ⟨q,hq⟩ := (t.allowed_iff _).mp hb
    have hh : R.flip.Rel B (h,b) (turn (back q)) := by rwa [turn_back]
    exact ⟨p,back q,⟨a,hp⟩,⟨b,hh⟩,Units.ext (R.faithful ((reverse t hp hh).symm.trans he))⟩
  · rintro ⟨p,q,⟨a,hp⟩,⟨b,hq⟩,rfl⟩
    refine ⟨a,b,(s.allowed_iff _).mpr ⟨p,hp⟩,?_,reverse t hp hq⟩
    rw [← R.flip_range]
    exact (t.allowed_iff _).mpr ⟨_,hq⟩

end Regular

end GI.Auxiliary.Common
