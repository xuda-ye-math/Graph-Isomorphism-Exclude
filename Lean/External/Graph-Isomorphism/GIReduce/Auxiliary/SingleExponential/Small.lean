module

public import GIReduce.Auxiliary.SingleExponential.Correction
public import GITheory.Bound.Layers.Orbit

@[expose] public section

/-!
# A capped scan with a physical reply

The cap is a working bound on the group order. It also bounds the
number of tests on a rejected instance. Only positive replies require
one last test on the compressed representative.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Small

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u w

variable {F : Type w} {V C : Type u} {G X : Type} [Field F] [Group G]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V] (q : Input F G X V C)
  [Fintype X] [DecidableEq X] [DecidableEq G] [DecidableEq F]
  {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
  (cap : ℕ) (small : Nat.card G ≤ cap)

def labels := Mixed.enumerate q.gens cap

def accepted := (labels q cap).filter (q.check e)

def pieces := (accepted q e cap).map fun g => (⟨[],g⟩ : GeneratorCoset G)

def raw := GeneratorCoset.mergeSuccesses (pieces q e cap)

include small

omit [DecidableEq F] in
theorem labels_eq : labels q cap = q.listing := by
  let : Finite G := q.finite_group
  let := Fintype.ofFinite G
  have h : (Sift.orbitReps (regular G) 1 q.gens).length ≤ Nat.card G :=
    Mixed.enumerate_length _ _
  exact (Sift.stages_eq_orbitReps _ _ _ (h.trans small)).trans
    (Sift.stages_eq_orbitReps _ _ _ (h.trans q.count_eq.ge)).symm

omit [DecidableEq F] [DecidableEq X] in
theorem count : (labels q cap).length ≤ cap := by
  let : Finite G := q.finite_group
  exact (Mixed.enumerate_length _ _).trans small

theorem accepted_iff (g : G) : g ∈ accepted q e cap ↔ g ∈ q.solutions := by
  rw [accepted,labels_eq q cap small,List.mem_filter,q.check_iff,and_iff_right (q.listed g)]

theorem pieces_eq : pieces q e cap = q.successes e := by
  rw [pieces,accepted,labels_eq q cap small]
  rfl

theorem raw_exact : answers (raw q e cap) = q.solutions := by
  rw [raw,pieces_eq q e cap small]
  exact (GeneratorCoset.mergeSuccesses_correct _ ((q.successes_eq e).symm ▸ q.ternary)).trans
    (q.successes_eq e)

omit [DecidableEq X] in
theorem raw_length {a : GeneratorCoset G} (ha : raw q e cap = some a) :
    a.generators.length ≤ cap := by
  have h : (accepted q e cap).length ≤ cap :=
    (List.length_filter_le _ _).trans (count q cap small)
  unfold raw pieces at ha
  cases hx : accepted q e cap with
  | nil => rw [hx] at ha; contradiction
  | cons g l =>
    rw [hx] at h ha
    cases Option.some.inj ha
    rw [GeneratorCoset.length_mergeList]
    simpa [Function.comp_def] using h

def compressed : q.Reply := by
  let : Finite G := q.finite_group
  exact ⟨BudgetTest.shorten q.member (raw q e cap),
    (BudgetTest.shorten_exact _ q.member_spec _).trans (raw_exact q e cap small),
    BudgetTest.shorten_limit _ q.member_spec _⟩

def solve := corrected q e (compressed q e cap small)

theorem ordered : (solve q e cap small).forget.answer = (q.scan e).answer := by
  rw [solve,corrected_exact]
  change BudgetTest.shorten q.member (raw q e cap) = _
  rw [raw,pieces_eq q e cap small]
  rfl

def tests := labels q cap ++ ((compressed q e cap small).answer.map GeneratorCoset.rep).toList

theorem tests_le : (tests q e cap small).length ≤ cap + 1 := by
  rw [tests,List.length_append]
  apply Nat.add_le_add (count q cap small)
  cases (compressed q e cap small).answer <;> simp

theorem rejection (h : q.solutions = ∅) :
    (solve q e cap small).answer = none ∧ tests q e cap small = labels q cap ∧
    (labels q cap).length ≤ cap ∧ ∀ g ∈ labels q cap, atLabel q e g = none := by
  have hn := (solve q e cap small).none_iff.mpr h
  have he : (compressed q e cap small).answer = none := by
    rw [← recover_map q e (compressed q e cap small)]
    exact Option.map_eq_none_iff.mpr hn
  refine ⟨hn,by rw [tests,he]; simp,count q cap small,fun g _ => ?_⟩
  cases hx : atLabel q e g with
  | none => rfl
  | some u =>
    have hg := (success q e g).mp (by rw [hx]; rfl)
    rw [h] at hg
    contradiction

theorem price {s a b N : ℕ} (rate : cap ≤ 2^(a*s)*(N+2)^b) :
    (tests q e cap small).length ≤ 2^(a*s)*(N+2)^(b+1) := by
  rw [pow_succ,← mul_assoc]
  have hp : 0 < 2^(a*s)*(N+2)^b := by positivity
  exact (tests_le q e cap small).trans ((Nat.add_le_add rate hp).trans
    ((Nat.mul_two _).ge.trans (Nat.mul_le_mul_left _ (by omega))))

end GI.Auxiliary.SingleExponential.Small
