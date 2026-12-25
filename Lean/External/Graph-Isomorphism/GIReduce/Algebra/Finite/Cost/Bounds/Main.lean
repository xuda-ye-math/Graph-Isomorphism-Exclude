module

public import GIReduce.Algebra.Finite.Cost.Bounds.Secondary

@[expose] public section

/-!
# Charging the actual decomposition tree

Every main call uses the computed search on the current frame. Its
bounds control cut sizes, coset generator lengths and the roster of
the bounded-width routine. The branch list is the solver's own list
of transversal representatives.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Schedule

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {D extra H : ℕ} {E : Engine.{u,v} p P D extra} {c : Capacity P}
    {T : Rates.{u,v} p c} (S : Schedule E T H)

def positive (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension)
    (hD : N.dimension ≤ D) (e : Fits c N (4*N.dimension+H+1)) (hx : S.valid N x) :
    Ticket T (E.positive (effective p P) N x hn hD) (4*N.dimension+H+1) := by
  rw [Engine.positive]
  refine ⟨?_,shortened _⟩
  have hs : Frame.Decision.fits N ((effective p P).choose N hn) := Frame.search_fits hn
  cases he : (effective p P).choose N hn with
  | cut C =>
    rw [he] at hs
    refine S.split N x hD C _ _ _ _ _ (by omega) e hx hs (T.main e hn) ?_ ?_
    · intro R y er hy
      have ht : 4*R.frame.dimension+H+1 ≤ 4*N.dimension+H := by
        have := R.dimension.trans_lt C.lower_lt
        omega
      exact (positive R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (C.lower_lt.le.trans hD)) (er.weaken ht) hy).relax
        (Nat.pow_le_pow_left R.dimension.le _) ht
    · intro R y er hy
      have ht : 4*R.frame.dimension+H+1 ≤ 4*N.dimension+H := by
        have := R.dimension.trans_lt C.upper_lt
        omega
      exact (positive R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD)) (er.weaken ht) hy).relax
        (Nat.pow_le_pow_left R.dimension.le _) ht
  | commuting s hi ha =>
    rw [he] at hs
    have hk : N.dimension^29 ≤ branchCap c.b :=
      (Nat.pow_le_pow_left (N.dimension_width.trans e.width) _).trans (Nat.le_add_right _ _)
    refine branchReport (T := T) N e s hi hk (E.closed N x) _ ?_ (T.main e hn)
    intro w
    have ht : (N.restrict s).dimension+H ≤ 4*N.dimension+H := by rw [Frame.restrict_dimension]; omega
    exact (S.abelian (N.restrict s) (E.branch N x s w) hn hD ha
      ((e.restrict s hs).weaken (Nat.le_succ_of_le ht)) (S.shift N x s w hx)).restore (E.branch_exact N x s w) ht
  | blocks s m hm hi B =>
    rw [he] at hs
    have hk : m^14 ≤ branchCap c.b :=
      (Nat.pow_le_pow_left (hs.1.trans (hs.2.1.trans e.pairCount)) _).trans (Nat.le_add_left _ _)
    refine branchReport (T := T) N e s hi hk (E.closed N x) _ ?_ (T.main e hn)
    intro w
    have hb : FamilySize c B := ⟨hs.2.1.trans e.pairCount,hs.2.2.1⟩
    have ht : (N.restrict s).dimension+3*(N.dimension/m)+H+2 ≤ 4*N.dimension+H := by
      have := Nat.div_lt_self hn hm
      rw [Frame.restrict_dimension]
      omega
    refine (S.narrow (N.dimension/m)
      (fun L y h₁ _ h₃ => E.positive (effective p P) L y h₁ h₃)
      ?_ (N.restrict s) (E.branch N x s w) hn hD B hb
      ((e.expand s hs.2.2.2).weaken ht) (S.shift N x s w hx)).restore (E.branch_exact N x s w) ht
    intro L y h₁ h₂ h₃ el hy
    exact positive L y h₁ h₃ el hy
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt
  · exact h₂.trans_lt (Nat.div_lt_self hn hm)

theorem relaxed {G : Type*} [Group G] {T : Set G} {a b : ℕ}
    (r : Result T extra a) (h : a ≤ b) : (r.relax h).work = r.work := rfl

def solve (N : Frame.{u,v} p P) (x : E.Job N) (hD : N.dimension ≤ D)
    (e : Fits c N (4*N.dimension+H+2)) (hx : S.valid N x) :
    Report T.total (E.solve (effective p P) N x hD).work (4*N.dimension+H+2) := by
  rw [Engine.solve]
  split
  · rename_i hn
    rw [relaxed]
    exact (S.positive N x hn hD (e.weaken (Nat.le_succ _)) hx).report.visit
      (plus (T.start e) (free _))
  · rw [relaxed,S.zero]
    exact (Report.leaf (plus (T.start e) (free _))).relax (by omega)

end GI.FiniteAlgebra.Dispatch.Cost.Schedule
