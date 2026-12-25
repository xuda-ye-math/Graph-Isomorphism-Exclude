module

public import GIReduce.Bound.Enumeration.Ordinary.Prepay
public import GIReduce.Bound.Enumeration.Ordinary.Relative.Transport
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Cyclic

@[expose] public section

/-!
# The terminal table solver on the visible permutation quotient
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Threshold

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

export GI.Faithful.Ordinary.Frame.Quartic.Threshold (representatives units computed empty complete units_le merge correct charge priced index_bound auxiliary)

set_option exponentiation.threshold 32768

variable {p d u w v e k : ℕ} {hd : 5 ≤ d} [Fact p.Prime] {P : Type}
    [Fintype P] [DecidableEq P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u}
    {t : Raised.Plan} {j : Internal d} {R : Frame j} {r r₀ : Rates}
    {find w₀ c₀ : Monomial}

variable {β : ℕ} [GI.Enumeration.Cells β]

def work (r₀ : Rates) (w₀ c₀ : Monomial) :=
  Stage.expense (AffineSolve.Enumeration.rates r₀) (AffineSolve.Enumeration.time r₀ w₀ c₀) (AffineSolve.Enumeration.cap c₀)

def rate (t : Raised.Plan) (r r₀ : Rates) (w₀ c₀ : Monomial) :=
  Model.budgetRate t (work r₀ w₀ c₀) (AffineSolve.Enumeration.count r) (AffineSolve.Enumeration.rates r₀)

variable (S : A.LiftList C) (core : Core t hd k) (budget : Mixed.Budget t e)
    (grant : Reserve.Grants t find (rate t r r₀ w₀ c₀) j)
    (get : Terminal.Enumeration.MatchProvider r d) (price : AffineSolve.Enumeration.Uniform d r r₀ w₀ c₀)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile) (y : N.VectorPair)

def smallIndex (hd : 5 ≤ d) (R : Frame j) (h : representatives S.gens (vectorSize t j) ≠ []) :
    TerminalAnswer R t N y where
  body := .charge (charge S.gens S.solvable_restriction y (vectorSize t j))
    (.done (merge S.gens S.solvable_restriction y h).answer)
  valid _ _ := correct S.gens S.solvable_restriction y h
  localCost _ := by
    rw [Query.localCost,Query.localCost,Nat.add_zero]
    have h₂ := (by decide : 2 ≤ 16).trans hn.large
    exact (priced S.gens S.solvable_restriction y h hn (S.list_bound hn)
      (Relative.vector_degree budget j)).trans
        ((Nat.le_add_left _ _).trans (RelativeRate.budget_work grant hd h₂))
  requests _ := Nat.zero_le _

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def largeIndex : TerminalAnswer R t N y :=
  let limits := RelativeRate.budget_limits grant A path core.models core.estimates budget
    S.terminal (index_bound S core budget path)
  let packet := AffineSolve.Enumeration.vector hd core.models get price S hn y
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have hc := AffineSolve.Enumeration.count_le hn.large price
  { body := .charge (units S.gens (vectorSize t j) + S.units) (Terminal.run limits packet.body)
    valid f hf := packet.sound limits f hf
    localCost f := by
      rw [Query.localCost,Nat.add_comm]
      exact (Nat.add_le_add (Stage.Enumeration.converted packet limits f hd h₂ hc).1
        (auxiliary S budget hn)).trans (RelativeRate.budget_work grant hd h₂)
    requests f := (Stage.Enumeration.converted packet limits f hd h₂ hc).2.1.trans
      (RelativeRate.budget_calls grant) }

def fromTables : Prepared.Terminal R t e :=
  fun _ _ _ S hn _ path y =>
    if h : representatives S.gens (vectorSize t j) = [] then
      largeIndex S core budget grant get price hn path y
    else smallIndex S budget grant hn y hd R h

theorem fromTables_large (hr : A.roots.length ≤ (vectorSize t j)^12)
    (f : R.ShortAnswers t.rules) (z : R.Request t.rules)
    (hz : z ∈ (fromTables core budget grant get price N A C S hn hr path y).body.requests f) :
    (vectorSize t j)^12 < (A.cyclicGroup C).index := by
  by_cases h : representatives S.gens (vectorSize t j) = []
  · exact (empty S.gens h).trans_eq S.index_eq
  rw [fromTables,dite_eq_right h] at hz
  exact False.elim (List.not_mem_nil hz)

end GI.Faithful.Ordinary.Frame.Enumeration.Threshold
