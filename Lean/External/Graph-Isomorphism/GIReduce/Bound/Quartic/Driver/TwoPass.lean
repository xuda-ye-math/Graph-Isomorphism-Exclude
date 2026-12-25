module

public import GIReduce.Bound.Quartic.Driver.Filter

@[expose] public section

/-!
# The two structural passes at the quartic scales

The first pass records the encoded length and logarithmic order of the
intermediate presentation. The second pass depends only on that presentation.
Relabelling preserves each faithful packet and its reply type.
-/

namespace GI.Quartic

open GI.Faithful

variable {d : ℕ}

abbrev First (p : Parameters) (x : Faithful.Input d) :=
  {j : Internal d // j.measure ≤ p.domains.length.eval (requestScale d) (x.degree + 2) ∧
    (j.logOrder + 1) ^ 2 ≤ x.degree *
      (p.domains.order.eval (requestScale d) (logSize x.degree + 1)) ^ 2}

abbrev Second (p : Parameters) (j : Internal d) :=
  {y : Faithful.Input d // y.degree ≤ (j.logOrder + 1) *
    p.domains.domain.eval (requestScale d) (Nat.clog 2 j.measure + 1)}

structure Cut (p : Parameters) (d : ℕ) where
  expand (x : Faithful.Input d) : 1 < x.degree → requestScale d < x.degree + 2 →
    Query (fun j : First p x => j.val.Reply) x.Reply

structure Passes (p : Parameters) (d : ℕ) where
  cut : Quartic.Cut p d
  trivialTop (j : Internal d) : Query (fun y : Second p j => y.val.Reply) j.Reply

variable {p : Parameters}

abbrev relabel (hd : 5 ≤ d) (x : Faithful.Input d) (j : First p x) (y : Second p j.val) :
    Proposal p x :=
  ⟨y.val, two_pass (p := p.domains) hd j.property.1 j.property.2 y.property⟩

theorem relabel_compact (hd : 5 ≤ d) (x : Faithful.Input d) (j : First p x)
    (y : Second p j.val) :
    (relabel hd x j y).val.measure ≤ (y.val.degree + 2) ^ 5 :=
  y.val.toInternal.compressed_size y.val.compact

namespace Cut

variable (C : Quartic.Cut p d)

def Correct : Prop :=
  ∀ (x : Faithful.Input d) hs hp (f : ∀ j : First p x, j.val.Reply),
    (∀ j ∈ (C.expand x hs hp).requests f, j.val.Good (f j)) →
      x.Good ((C.expand x hs hp).run f)

def Priced : Prop :=
  ∀ (x : Faithful.Input d) hs hp (f : ∀ j : First p x, j.val.Reply),
    Query.Within (fun j => j.val.measure) f (C.expand x hs hp)
      (limits p.first d (x.degree + 2))

end Cut

namespace Passes

variable (T : Passes p d) (hd : 5 ≤ d)

def second (x : Faithful.Input d) (j : First p x) :
    Query (fun y : Proposal p x => y.val.Reply) j.val.Reply :=
  Query.reindex (Reply := fun y : Proposal p x => y.val.Reply)
    (relabel hd x j) (T.trivialTop j.val)

def expansion : Expansion p d where
  expand x hs hp := (T.cut.expand x hs hp).substitute (T.second hd x)

structure Correct : Prop where
  cut : T.cut.Correct
  trivialTop (j : Internal d) (f : ∀ y : Second p j, y.val.Reply) :
    (∀ y ∈ (T.trivialTop j).requests f, y.val.Good (f y)) →
      j.Good ((T.trivialTop j).run f)

structure Priced : Prop where
  cut : T.cut.Priced
  trivialTop (j : Internal d) (f : ∀ y : Second p j, y.val.Reply) :
    Query.Within (fun y => y.val.measure) f (T.trivialTop j)
      (limits p.secondPrice d j.measure)

/-- A separate copy of the second dialogue runs at each occurrence in
the first trace. The flat map retains the order of both stages. -/
theorem requests (x : Faithful.Input d) (hs : 1 < x.degree)
    (hp : requestScale d < x.degree + 2) (f : Replies p x) :
    ((T.expansion hd).expand x hs hp).requests f =
      ((T.cut.expand x hs hp).requests (Query.induced (T.second hd x) f)).flatMap
        (fun j : First p x => ((T.trivialTop j.val).requests
          (fun y => f (relabel hd x j y))).map (relabel hd x j)) := by
  rw [expansion, Query.requests_substitute]
  simp only [second, Query.reindex_requests]

theorem localCost (x : Faithful.Input d) (hs : 1 < x.degree)
    (hp : requestScale d < x.degree + 2) (f : Replies p x) :
    ((T.expansion hd).expand x hs hp).localCost f =
      (T.cut.expand x hs hp).totalCost (Query.induced (T.second hd x) f)
        (fun j : First p x => (T.trivialTop j.val).localCost (fun y => f (relabel hd x j y))) := by
  rw [expansion, Query.localCost_substitute, Query.totalCost]
  simp only [second, Query.reindex_cost]

theorem correct (h : T.Correct) : (T.expansion hd).Correct := by
  intro x hs hp f hf
  rw [expansion, Query.run_substitute]
  apply h.cut
  intro j hj
  rw [Query.induced, second, Query.reindex_run]
  apply h.trivialTop
  intro y hy
  apply hf (relabel hd x j y)
  rw [T.requests]
  exact List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem priced (h : T.Priced) : (T.expansion hd).Priced := by
  intro x hs hp f
  apply within_substitute (by omega) (h.cut x hs hp _)
  intro j _
  exact Query.reindex_within _ _ (h.trivialTop j.val _)

end Passes
end GI.Quartic
