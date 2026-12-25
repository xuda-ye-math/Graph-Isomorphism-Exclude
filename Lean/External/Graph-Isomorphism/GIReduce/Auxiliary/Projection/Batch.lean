module

public import GIReduce.Auxiliary.Projection.Requested
public import GITheory.Auxiliary.Projection.Algebra

@[expose] public section

/-!
# Test a generator list and keep the passing corrections

Every entry is visited at most once. Failure certifies a missing
permutation label. A successful pass retains the original order and
multiplicity of the list.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Stage

variable {p k m n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff)
  {S : Stage A.operators B.operators x} (e : Basis (Fin r) F S.E)
  (y : V)

def batch : List G → Option (List A.Pair)
  | [] => some []
  | g::l => (Side.firstUnit d b A a e x y g).bind fun u =>
    (batch l).map (List.cons (g,u))

theorem batch_some {l : List G} {t : List A.Pair} (h : batch d b a e y l = some t) :
    t.map A.label = l ∧ ∀ r ∈ t, S.Pass y (A.matrix r) := by
  induction l generalizing t with
  | nil =>
    simp only [batch,Option.some.injEq] at h
    subst t
    simp
  | cons g l ih =>
    rw [batch] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨he,hp⟩ := ih ht
    refine ⟨by rw [List.map_cons,he]; rfl,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact Side.firstUnit_some d b a e x y g (S.cross.right _) hu
    · exact hp r hr

theorem batch_iff (l : List G) :
    (batch d b a e y l).isSome ↔ ∀ g ∈ l, g ∈ A.question S.E x y := by
  induction l with
  | nil => simp [batch]
  | cons g l ih =>
    rw [batch,List.forall_mem_cons,← ih,← Side.firstUnit_iff d b a e x y g (S.cross.right _)]
    cases Side.firstUnit d b A a e x y g <;> simp

end Stage

end GI.Auxiliary.Projection
