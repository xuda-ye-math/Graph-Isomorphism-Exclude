module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Threshold
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Cyclic
public import GIReduce.Abelian.Types.Ordinary.Quartic.Prepared

@[expose] public section

/-!
# Terminal transport after a cyclic restriction

Charge the bounded coset search once. On success each representative
leads to a solvable restriction on the same permutation cover. On
failure only a relative dialogue for a large cyclic index remains.
Its requests use the reached top and the actual quotient, while the
local work also pays for the invisible kernel probe.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.Threshold

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative

set_option exponentiation.threshold 32768

variable {p d u w v e k : ℕ} {hd : 5 ≤ d} [Fact p.Prime] {P : Type}
    [Fintype P] [DecidableEq P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u}
    {t : Raised.Plan} {j : Internal d} {R : Frame j} {r : Rates}
    (S : A.LiftList C) (core : Core t hd k) (budget : Mixed.Budget t e)
    (permit : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile)

include core budget path in
theorem index_bound (hz : R.topLog = 0) :
    S.terminal.top.logIndex ≤ (d + 2 + Nat.clog 2 j.measure)^t.depth := by
  have h := Mixed.Vector.terminal_index_wide A.top C.D path core.models core.estimates
    budget (Fact.out : Nat.Prime p).one_lt C.index
  rw [hz,Nat.zero_add] at h
  exact S.index.trans_le h

include hn budget in
theorem auxiliary : units S.gens (vectorSize t j) + S.units ≤ (vectorSize t j)^32768 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  exact Size.up h₂ (Size.plus h₂ (units_le S.gens hn (S.list_bound hn))
    (S.units_le hn (vector_degree budget j))) (by decide)

variable (y : N.VectorPair)

def success (hd : 5 ≤ d) (R : Frame j) (h : representatives S.gens (vectorSize t j) ≠ []) :
    TerminalAnswer R t N y where
  body := .charge (charge S.gens S.solvable_restriction y (vectorSize t j))
    (.done (merge S.gens S.solvable_restriction y h).answer)
  valid _ _ := correct S.gens S.solvable_restriction y h
  localCost _ := by
    rw [Query.localCost,Query.localCost,Nat.add_zero]
    have h₂ := (by decide : 2 ≤ 16).trans hn.large
    exact (priced S.gens S.solvable_restriction y h hn (S.list_bound hn)
      (vector_degree budget j)).trans ((Nat.le_add_left _ _).trans (RelativeRate.work hd permit h₂))
  requests _ := Nat.zero_le _

def failure (packet : Relative.Packet r (vectorSize t j) A y) :
    TerminalAnswer R t N y :=
  let limits := RelativeRate.limits permit A path core.models core.estimates budget
    S.terminal (index_bound S core budget path)
  { body := .charge (units S.gens (vectorSize t j) + S.units) (Terminal.run limits packet.body)
    valid f hf := Terminal.projected limits packet.body f packet.priced packet.valid hf
    localCost f := by
      rw [Query.localCost,Nat.add_comm]
      have h₂ := (by decide : 2 ≤ 16).trans hn.large
      exact (Nat.add_le_add (Terminal.priced limits packet.body f ((by decide : 2 ≤ 5).trans hd)
        h₂ packet.priced).1 (auxiliary S budget hn)).trans (RelativeRate.work hd permit h₂)
    requests f := by
      have h₂ := (by decide : 2 ≤ 16).trans hn.large
      exact (Terminal.priced limits packet.body f ((by decide : 2 ≤ 5).trans hd)
        h₂ packet.priced).2.1.trans (RelativeRate.calls permit) }

abbrev Large (R : Frame j) (t : Raised.Plan) (e : ℕ) (r : Rates) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (C : Split.Cyclic A.top.ker d u), A.LiftList C →
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → (vectorSize t j)^12 < (A.cyclicGroup C).index →
    ∀ y : N.VectorPair, Relative.Packet r (vectorSize t j) A y

def install (packet : Large R t e r) : Prepared.Terminal R t e :=
  fun N A C S hn hr path y =>
    if h : representatives S.gens (vectorSize t j) = [] then
      failure S core budget permit hn path y
        (packet N A C S hn hr path ((empty S.gens h).trans_eq S.index_eq) y)
    else success S budget permit hn y hd R h

end GI.Faithful.Ordinary.Frame.Quartic.Threshold
