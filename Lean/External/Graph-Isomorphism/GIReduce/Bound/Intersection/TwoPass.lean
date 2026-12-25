module

public import GIReduce.Bound.Intersection.Filter
public import GIReduce.Bound.Pass.Requests
public import GITheory.Bound.Intersection.TwoPass

@[expose] public section

/-!
# I4. Linking the cut and trivial-top dialogues

The first service produces full ambient presentations. The second is passed
one such presentation at a time. Its type has no parent parameter, so its
output request cannot depend on a separate copy of the parent data. Each
new faithful input has a compression certificate in its own degree.
-/

namespace GI.Faithful

universe u v w z

/-- `Q` is the faithful input type and `J` is the intermediate presentation type. -/
structure Presentations {Q : Type u} (L : Layout Q) (J : Type w) where
  bounds : DomainBounds
  bits : J → ℕ
  /-- The order appears only in proofs of the two estimates. -/
  logOrder : J → ℕ → Prop
  inputBits : Q → ℕ
  compression : ℕ

namespace Presentations

variable {Q : Type u} {J : Type w} {L : Layout Q} (p : Presentations L J)

abbrev First (x : Q) :=
  {j : J // ∃ l, p.logOrder j l ∧ p.bounds.First L.sc (L.degree x) (p.bits j) l}

abbrev Second (j : J) :=
  {y : Q // (∀ l, p.logOrder j l → p.bounds.Second L.sc (p.bits j) l (L.degree y)) ∧
    p.inputBits y ≤ (L.degree y + 2) ^ p.compression}

abbrev Proposed (x : Q) :=
  L.Proposed p.bounds.candidate.param p.bounds.candidate.size x

abbrev relabel (x : Q) (j : p.First x) (y : p.Second j.val) : p.Proposed x :=
  ⟨y.val, by
    obtain ⟨l, hl, h⟩ := j.property
    exact DomainBounds.combine h (y.property.1 l hl)⟩

end Presentations

/-- `cut` and `trivialTop` are relative algorithms. Neither takes a recursive
solver as an argument. All choices of grouping and answer pullback live in
their finite dialogues. -/
structure TwoPass {Q : Type u} {J : Type w} {L : Layout Q}
    (p : Presentations L J) (Reply : Q → Type v) (Answer : J → Type z) where
  trivial (x : Q) : L.degree x ≤ 1 → Reply x × ℕ
  small (x : Q) : L.degree x ≤
    L.smallLimit p.bounds.candidate.param p.bounds.candidate.size → Reply x × ℕ
  cut (x : Q) : 1 < L.degree x → L.sc.P < L.degree x + 2 →
    Query (fun j : p.First x => Answer j.val) (Reply x)
  trivialTop (j : J) : Query (fun y : p.Second j => Reply y.val) (Answer j)

namespace TwoPass

variable {Q : Type u} {J : Type w} {L : Layout Q} {p : Presentations L J}
    {Reply : Q → Type v} {Answer : J → Type z} (T : TwoPass p Reply Answer)

def second (x : Q) (j : p.First x) :
    Query (fun y : p.Proposed x => Reply y.val) (Answer j.val) :=
  Query.reindex (Reply := fun y : p.Proposed x => Reply y.val)
    (p.relabel x j) (T.trivialTop j.val)

def stage : Stage L Reply p.bounds.candidate.param p.bounds.candidate.size where
  trivial := T.trivial
  small := T.small
  expand x hs hp := (T.cut x hs hp).substitute (T.second x)

/-- Only the intermediate presentation is charged to the second service.
No child inherits a bound on the length of its parent's representation. -/
theorem compressed (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
    (f : ∀ y : p.Proposed x, Reply y.val)
    (y : p.Proposed x) (hy : y ∈ (T.stage.expand x hs hp).requests f) :
    p.inputBits y.val ≤ (L.degree y.val + 2) ^ p.compression := by
  rw [stage, Query.requests_substitute] at hy
  obtain ⟨j, _, hy⟩ := List.mem_flatMap.mp hy
  rw [second, Query.reindex_requests] at hy
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  exact v.property.2

/-- Local hypotheses are restricted to replies on the actual path. -/
structure Correct (good : ∀ x, Reply x → Prop) (exactAnswer : ∀ j, Answer j → Prop) : Prop where
  trivial (x : Q) (hs : L.degree x ≤ 1) : good x (T.trivial x hs).1
  small (x : Q) (hs : L.degree x ≤
      L.smallLimit p.bounds.candidate.param p.bounds.candidate.size) : good x (T.small x hs).1
  cut (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
      (f : ∀ j : p.First x, Answer j.val) :
    (∀ j ∈ (T.cut x hs hp).requests f, exactAnswer j.val (f j)) →
      good x ((T.cut x hs hp).run f)
  trivialTop (j : J) (f : ∀ y : p.Second j, Reply y.val) :
    (∀ y ∈ (T.trivialTop j).requests f, good y.val (f y)) →
      exactAnswer j ((T.trivialTop j).run f)

theorem stage_correct {good : ∀ x, Reply x → Prop} {exactAnswer : ∀ j, Answer j → Prop}
    (h : T.Correct good exactAnswer) : T.stage.Correct good := by
  refine ⟨h.trivial, h.small, ?_⟩
  intro x hs hp f hf
  rw [stage, Query.run_substitute]
  apply h.cut
  intro j hj
  rw [Query.induced, second, Query.reindex_run]
  apply h.trivialTop
  intro y hy
  apply hf (p.relabel x j y)
  rw [stage, Query.requests_substitute]
  refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
  rw [second, Query.reindex_requests]
  exact List.mem_map.mpr ⟨y, hy, rfl⟩

theorem solve_correct {good : ∀ x, Reply x → Prop} {exactAnswer : ∀ j, Answer j → Prop}
    (h : T.Correct good exactAnswer) (x : Q) :
    good x (T.stage.driver.solve x).answer :=
  T.stage.solve_correct (T.stage_correct h) x

/-- The first price describes a run at size `s+2`. The second price is for
one intermediate presentation, charged at that presentation's actual size. -/
structure Priced (firstPrice secondPrice : Bound.Prices) (direct : ℕ) : Prop where
  trivial (x : Q) (hs : L.degree x ≤ 1) : (T.trivial x hs).2 ≤ L.sc.F ^ direct
  small (x : Q) (hs : L.degree x ≤
      L.smallLimit p.bounds.candidate.param p.bounds.candidate.size) :
    (T.small x hs).2 ≤ L.sc.F ^ direct
  cut (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
      (f : ∀ j : p.First x, Answer j.val) :
    Query.Within (fun j => p.bits j.val) f (T.cut x hs hp) (firstPrice.limits L.sc (L.degree x + 2))
  trivialTop (j : J) (f : ∀ y : p.Second j, Reply y.val) :
    Query.Within (fun y => p.inputBits y.val) f (T.trivialTop j)
      (secondPrice.limits L.sc (p.bits j))

variable {firstPrice secondPrice : Bound.Prices} {direct : ℕ}

theorem expanded_price (hd : 2 ≤ L.sc.d) (h : T.Priced firstPrice secondPrice direct)
    (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
    (f : ∀ y : p.Proposed x, Reply y.val) :
    Query.Within (fun y => p.inputBits y.val) f (T.stage.expand x hs hp)
      ((firstPrice.thenRun secondPrice).limits L.sc (L.degree x + 2)) := by
  apply Bound.Prices.within_substitute hd (by omega) (h.cut x hs hp _)
  intro j _
  exact Query.reindex_within _ _ (h.trivialTop j.val _)

theorem stage_priced (hd : 2 ≤ L.sc.d) (h : T.Priced firstPrice secondPrice direct) :
    let price := firstPrice.thenRun secondPrice
    T.stage.Priced price.calls.param price.calls.size
      (max direct price.work.param) price.work.size := by
  let price := firstPrice.thenRun secondPrice
  have h₁ : L.sc.F ^ direct ≤ L.sc.F ^ (max direct price.work.param) :=
    Nat.pow_le_pow_right L.sc.F_pos (le_max_left _ _)
  have h₂ : L.sc.F ^ price.work.param ≤ L.sc.F ^ (max direct price.work.param) :=
    Nat.pow_le_pow_right L.sc.F_pos (le_max_right _ _)
  refine ⟨fun x hx => le_trans (h.trivial x hx) h₁, fun x hx => le_trans (h.small x hx) h₁, ?_⟩
  intro x hs hp f
  have he := T.expanded_price hd h x hs hp f
  exact ⟨he.2.1, le_trans he.1 (Nat.mul_le_mul_right _ h₂)⟩

theorem cost_bound (hd : 2 ≤ L.sc.d) (h : T.Priced firstPrice secondPrice direct) (x : Q) :
    let price := firstPrice.thenRun secondPrice
    let branch := price.calls.param + price.calls.size
    (T.stage.driver.solve x).tree.cost ≤ Budget 1 (max direct price.work.param)
      (max price.work.size branch + 1 + 1 + 4 * (2 * branch)) (L.degree x) L.sc.d :=
  T.stage.cost_bound (T.stage_priced hd h) x

end TwoPass

end GI.Faithful
