module

public import GIReduce.Auxiliary.Common.Two

@[expose] public section

/-!
# Records between common-algebra restrictions

A record carries an explicit row list, one unit lift per supplied
generator on each side, and the equality to the original label set.
The target is always a unit in the current subalgebra.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t)
    (T : Set (G × H))

variable [Finite M]

structure Record (C : Subalgebra F M) where
  rows : Rows C t
  target : Mˣ
  inside : target.val ∈ C
  exact : T = R.within A B C target
  first : f.support.Lifts C
  second : g.support.Lifts C.op
  left : first.pairs.map Prod.fst = f.gens
  right : second.pairs.map Prod.fst = g.gens

namespace Record

variable {f g T} {C : Subalgebra F M} (z : Record f g T C)

theorem first_length : z.first.pairs.length = f.gens.length :=
  (List.length_map _).symm.trans (congrArg List.length z.left)

theorem second_length : z.second.pairs.length = g.gens.length :=
  (List.length_map _).symm.trans (congrArg List.length z.right)

include z in
theorem first_full (i : G) : ∃ p : Mˣ, R.Label A i p ∧ p.val ∈ C := by
  obtain ⟨p,hp⟩ := z.first.surjective i
  exact ⟨p,z.first.le hp⟩

include z in
theorem second_full (j : H) : ∃ q : Mˣ, R.flip.Label B j (turn q) ∧ q.val ∈ C := by
  obtain ⟨q,hq⟩ := z.second.surjective j
  refine ⟨back q,?_⟩
  rw [turn_back]
  exact z.second.le hq

variable [DecidableEq F]

def leftRows : Rows (f.support.span C) t :=
  ⟨_,f.correct _ z.rows.span z.first,f.size _ _⟩

def rightRows : Rows (other g.support C) t :=
  Rows.back ⟨_,g.correct _ z.rows.turn.span z.second,g.size _ _⟩

def intersectionRows : Rows (meetSpans f.support g.support C) t :=
  z.leftRows.meet z.rightRows f.common

end Record

end Regular

end GI.Auxiliary.Common
