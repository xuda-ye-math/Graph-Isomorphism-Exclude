module

public import GIReduce.Bound.Cyclic.Rows

@[expose] public section

/-!
# Final projection from simultaneous power-quotient agreement

The full right coset contains the kernel needed to undo the paired
test. Compression uses the original faithful action of the cover, even
when the cyclic subgroup or the denominator is very large.
-/

namespace GI.Faithful.TopQuestion

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d)

def tested := t.checkLevels (t.J.degree + 1)

theorem tested_iff (z : t.Source × t.Source) :
    z ∈ answers t.tested.answer ↔
      z.1 ∈ t.left.solutions ∧ z.2 ∈ t.right.solutions ∧ t.target z.1 = t.target z.2 := by
  rw [tested,check_exact,t.targets]

theorem projection :
    Prod.fst '' answers t.tested.answer = t.left.solutions ∩ t.right.solutions := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hl,hr,he⟩ := (t.tested_iff z).mp hz
    have ht : z.1 * z.2⁻¹ ∈ t.target.ker :=
      MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])
    refine ⟨hl,?_⟩
    change z.1 ∈ RightSet _ _
    rw [rightSet_eq_of_mem (show z.2 ∈ RightSet _ _ from hr)]
    exact t.right_full ht
  intro hx
  exact ⟨(x,x),(t.tested_iff _).mpr ⟨hx.1,hx.2,rfl⟩,rfl⟩

def finishPairs (r : t.Pairs) : t.Reply :=
  BudgetTest.shorten (Relative.member t.faithful)
    (r.answer.map (GeneratorCoset.project (MonoidHom.fst _ _)))

theorem finish_exact (r : t.Pairs) :
    answers (t.finishPairs r) = Prod.fst '' answers r.answer := by
  rw [finishPairs,BudgetTest.shorten_exact _ (Relative.correct _ t.faithful_injective)]
  cases r.answer with
  | none => exact (Set.image_empty _).symm
  | some z => exact GeneratorCoset.project_correct _ _

theorem finish_short (r : t.Pairs) {z : GeneratorCoset t.Source}
    (h : t.finishPairs r = some z) : z.generators.length ≤ t.measure ^ 4 := by
  have : Finite t.Source := Finite.of_injective _ t.faithful_injective
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  have e := compressWith_length t.faithful t.faithful_injective
    (Relative.correct _ t.faithful_injective) u.generators
  rw [Nat.card_fin,← sq] at e
  exact e.trans ((Nat.pow_le_pow_left t.points_bound 2).trans_eq (pow_mul _ 2 2).symm)

def byPowers : t.Reply := t.finishPairs t.tested

theorem byPowers_good : t.Good t.byPowers :=
  ⟨(t.finish_exact t.tested).trans t.projection,fun _ he => t.finish_short _ he⟩

theorem tested_length {p : GeneratorCoset (t.Source × t.Source)} (h : t.tested.answer = some p) :
    p.generators.length ≤ (t.points + t.points) ^ 2 := by
  rw [tested,checkLevels] at h
  exact t.compare_length _ _ h

theorem tested_visits : t.tested.visits ≤ (t.J.degree + 1) * 2^(6*d) :=
  t.check_visits _

end GI.Faithful.TopQuestion
