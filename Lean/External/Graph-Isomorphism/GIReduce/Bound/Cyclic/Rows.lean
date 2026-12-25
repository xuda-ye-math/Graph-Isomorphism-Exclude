module

public import GIReduce.Bound.Cyclic.Agreement

@[expose] public section

/-!
# Comparing all local power quotients in the wreath product

Each comparison checks both the outer permutation and all local
entries. The pair coset from the preceding test is used as input,
even when it is a proper subcoset of the original direct product.
-/

namespace GI.Faithful.TopQuestion

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d)

abbrev powerTarget (j : ℕ) : t.Source →* Wreath (t.J.level j).cover.denote (Fin t.q) := Wreath.map (Fin t.q) (t.J.level j).cover.project

abbrev LayerSpace (j : ℕ) := Fin t.points ⊕ (Fin t.q × (t.J.level j).cover.denote)

def domain (j : ℕ) : Domain (t.powerTarget j) (t.LayerSpace j) :=
  Positions.combined _ (RightAction.ofPerm t.faithful)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective)
    (List.finRange _) List.mem_finRange (List.finRange _) List.mem_finRange
    (t.J.level j).listing (t.J.level j).covers

theorem domain_length (j : ℕ) :
    (t.domain j).points.length = t.points + t.q * (t.J.level j).order := by
  rw [domain,Positions.combined,List.length_append,List.length_map,List.length_map,
    List.length_product,List.length_finRange,List.length_finRange,(t.J.level j).length]

theorem targets (x y : t.Source) :
    (∀ j, 0 < j → j ≤ t.J.degree + 1 → t.powerTarget j x = t.powerTarget j y) ↔
      t.target x = t.target y := by
  constructor
  · intro h
    have ho := congrArg Wreath.outer (h 1 (by decide) (by omega))
    refine Wreath.ext (funext fun i => ?_) ho
    exact (t.J.project_all (x.base i) (y.base i)).mp
      fun j hj hn => congrFun (congrArg Wreath.base (h j hj hn)) i
  intro h j hj hn
  have ho := congrArg Wreath.outer h
  exact Wreath.ext (funext fun i => (t.J.project_all (x.base i) (y.base i)).mpr
    (congrFun (congrArg Wreath.base h) i) j hj hn) ho

abbrev Pairs := Report (t.Source × t.Source)

def compareLevel (j : ℕ) (r : t.Pairs) : t.Pairs :=
  letI := (t.J.level j).eqDenote
  letI := (t.J.level j).enumeration
  Positions.filterPairs (t.domain j) (Positions.numbers t.q) r

theorem compare_exact (j : ℕ) (r : t.Pairs) (z : t.Source × t.Source) :
    z ∈ answers (t.compareLevel j r).answer ↔
      z ∈ answers r.answer ∧ t.powerTarget j z.1 = t.powerTarget j z.2 := by
  let _ := (t.J.level j).eqDenote
  let _ := (t.J.level j).enumeration
  exact Set.ext_iff.mp
    (Positions.filterPairs_exact (t.domain j) (Positions.numbers t.q) r) z

theorem compare_visits (j : ℕ) (r : t.Pairs) :
    (t.compareLevel j r).visits ≤ r.visits + 2^(6*d) := by
  let _ := (t.J.level j).eqDenote
  let _ := (t.J.level j).enumeration
  apply (Positions.filterPairs_visits (t.domain j) (Positions.numbers t.q) r).trans
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ ((Fintype.card_fin _).le.trans t.short))) _

theorem compare_length (j : ℕ) (r : t.Pairs) {p : GeneratorCoset (t.Source × t.Source)}
    (h : (t.compareLevel j r).answer = some p) :
    p.generators.length ≤ (t.points + t.points)^2 := by
  let _ := (t.J.level j).eqDenote
  let _ := (t.J.level j).enumeration
  have e := Positions.filterPairs_length (t.domain j) (Positions.numbers t.q) r
    t.faithful t.faithful_injective h
  rwa [Nat.card_fin] at e

def checkLevels : ℕ → t.Pairs
  | 0 => ⟨some (input t.pair),0⟩
  | j+1 => t.compareLevel (j+1) (checkLevels j)

theorem check_exact (n : ℕ) (z : t.Source × t.Source) :
    z ∈ answers (t.checkLevels n).answer ↔
      z.1 ∈ t.left.solutions ∧ z.2 ∈ t.right.solutions ∧
        ∀ j, 0 < j → j ≤ n → t.powerTarget j z.1 = t.powerTarget j z.2 := by
  induction n with
  | zero =>
    rw [checkLevels]
    exact (input_iff t.pair z).trans
      ⟨fun h => ⟨h.1,h.2,fun _ _ _ => by omega⟩,fun h => ⟨h.1,h.2.1⟩⟩
  | succ n ih =>
    rw [checkLevels,t.compare_exact,ih]
    constructor
    · rintro ⟨⟨ha,hb,h⟩,he⟩
      refine ⟨ha,hb,fun j hj hn => ?_⟩
      rcases hn.eq_or_lt with rfl | hl
      · exact he
      exact h _ hj (Nat.le_of_lt_succ hl)
    exact fun ⟨ha,hb,h⟩ =>
      ⟨⟨ha,hb,fun j hj hn => h j hj (Nat.le_succ_of_le hn)⟩,h _ (by omega) le_rfl⟩

theorem check_visits (n : ℕ) : (t.checkLevels n).visits ≤ n * 2^(6*d) := by
  induction n with
  | zero => rw [checkLevels,zero_mul]
  | succ n ih =>
    rw [checkLevels, Nat.succ_mul]
    exact (t.compare_visits _ _).trans (Nat.add_le_add_right ih _)

end GI.Faithful.TopQuestion
