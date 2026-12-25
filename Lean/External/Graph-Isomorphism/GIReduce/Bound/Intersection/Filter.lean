module

public import GIReduce.Bound.Intersection.Driver
public import GIReduce.Query.Bounds
public import GITheory.Bound.Intersection.Candidate

@[expose] public section

/-!
# I4. Separating direct candidates from recursive requests

A large input produces an adaptive candidate dialogue. The resolver below
substitutes one recursive question or a local payment for each occurrence.
The two small-domain exits and the recursive test use only the integers
`s`, `v` and `P`. The absolute exponents justify calls to the small service.
-/

namespace GI.Faithful

universe u v

namespace Layout

variable {Q : Type u} (L : Layout Q)

abbrev Proposed (a b : ℕ) (x : Q) :=
  {y : Q // Candidate L.sc a b (L.degree x) (L.degree y)}

def smallLimit (a b : ℕ) : ℕ := L.sc.P ^ (fallbackPower a b + 1)

theorem threshold_le_limit (a b : ℕ) : L.sc.P ≤ L.smallLimit a b :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem rejected_le_limit {a b : ℕ} {x : Q} (hs : 1 < L.degree x)
    (hp : L.sc.P < L.degree x + 2) (y : L.Proposed a b x)
    (h : route L.sc.P (L.degree x) (L.degree y.val) ≠ .recurse) :
    L.degree y.val ≤ L.smallLimit a b := by
  have hf : L.degree x ^ 3 < L.degree y.val ^ 4 :=
    Nat.lt_of_not_ge fun he => h (recurse_iff.mpr ⟨hs, hp, he⟩)
  exact le_trans (direct_degree_bound y.property (direct_iff.mpr ⟨hs, hp, hf⟩))
    (Nat.pow_le_pow_right L.sc.P_pos (Nat.le_succ _))

end Layout

/-- Services for one faithful input. The expansion contains the cut and the
two passes. Each proposed child includes the squared degree estimate. -/
structure Stage {Q : Type u} (L : Layout Q) (Reply : Q → Type v) (a b : ℕ) where
  trivial (x : Q) : L.degree x ≤ 1 → Reply x × ℕ
  small (x : Q) : L.degree x ≤ L.smallLimit a b → Reply x × ℕ
  expand (x : Q) : 1 < L.degree x → L.sc.P < L.degree x + 2 →
    Query (fun y : L.Proposed a b x => Reply y.val) (Reply x)

namespace Stage

variable {Q : Type u} {L : Layout Q} {Reply : Q → Type v} {a b : ℕ}
    (S : Stage L Reply a b)

def resolve (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
    (y : L.Proposed a b x) :
    Query (fun z : L.Child x => Reply z.val) (Reply y.val) :=
  if h : route L.sc.P (L.degree x) (L.degree y.val) = .recurse then
    Query.request (Reply := fun z : L.Child x => Reply z.val) ⟨y.val, h⟩
  else
    let r := S.small y.val (L.rejected_le_limit hs hp y h)
    .charge r.2 (.done r.1)

def driver : Driver L Reply where
  step x :=
    if hs : L.degree x ≤ 1 then
      let r := S.trivial x hs
      .charge r.2 (.done r.1)
    else if hp : L.degree x + 2 ≤ L.sc.P then
      let r := S.small x (le_trans (by omega : L.degree x ≤ L.sc.P) (L.threshold_le_limit a b))
      .charge r.2 (.done r.1)
    else
      let hs' := Nat.lt_of_not_ge hs
      let hp' := Nat.lt_of_not_ge hp
      (S.expand x hs' hp').substitute (S.resolve x hs' hp')

/-- One expansion has independent bounds for requests and local work.
Small-service prices include all work on the compressed candidate. -/
structure Priced (i j e k : ℕ) : Prop where
  trivial (x : Q) (hs : L.degree x ≤ 1) : (S.trivial x hs).2 ≤ L.sc.F ^ e
  small (x : Q) (hs : L.degree x ≤ L.smallLimit a b) : (S.small x hs).2 ≤ L.sc.F ^ e
  expand (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
      (f : ∀ y : L.Proposed a b x, Reply y.val) :
    ((S.expand x hs hp).requests f).length ≤ L.sc.P ^ i * (L.degree x + 2) ^ j ∧
      (S.expand x hs hp).localCost f ≤ L.sc.F ^ e * (L.degree x + 2) ^ k

variable {i j e k : ℕ}

theorem resolution_price (h : S.Priced i j e k) (x : Q) (hs : 1 < L.degree x)
    (hp : L.sc.P < L.degree x + 2) (y : L.Proposed a b x)
    (f : ∀ z : L.Child x, Reply z.val) :
    ((S.resolve x hs hp y).requests f).length ≤ 1 ∧
      (S.resolve x hs hp y).localCost f ≤ L.sc.F ^ e := by
  unfold resolve
  split
  · simp
  · simpa [Query.requests, Query.localCost] using h.small y.val (L.rejected_le_limit hs hp y ‹_›)

theorem large_price {s P F cost : ℕ} (hp : P < s + 2)
    (h : cost ≤ F * (s + 2) ^ k + P ^ i * (s + 2) ^ j * F) :
    cost ≤ F * (s + 2) ^ (max k (i + j) + 1) := by
  let b := s + 2
  let m := max k (i + j)
  have h₁ : b ^ k ≤ b ^ m := Nat.pow_le_pow_right (by unfold b; omega) (le_max_left _ _)
  have h₂ : P ^ i * b ^ j ≤ b ^ m := by
    calc
      _ ≤ b ^ i * b ^ j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le _)
      _ = b ^ (i + j) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by unfold b; omega) (le_max_right _ _)
  calc
    _ ≤ _ := h
    _ ≤ F * b ^ m + b ^ m * F := Nat.add_le_add
      (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_right _ h₂)
    _ = F * (b ^ m * 2) := by rw [Nat.mul_comm (b ^ m) F, Nat.mul_two, Nat.mul_add]
    _ ≤ F * (b ^ m * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold b; omega))
    _ = _ := by rw [Nat.pow_succ]

theorem driver_priced (h : S.Priced i j e k) :
    S.driver.Priced i j e (max k (i + j) + 1) := by
  intro x f
  have hbase : L.sc.F ^ e ≤ L.sc.F ^ e * (L.degree x + 2) ^ (max k (i + j) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  unfold driver
  dsimp only
  split
  · refine ⟨Nat.zero_le _, ?_⟩
    simpa [Query.localCost] using le_trans (h.trivial x ‹_›) hbase
  split
  · refine ⟨Nat.zero_le _, ?_⟩
    simpa [Query.localCost] using le_trans (h.small x
      (le_trans (by omega : L.degree x ≤ L.sc.P) (L.threshold_le_limit a b))) hbase
  rename_i hs hp
  have hs' := Nat.lt_of_not_ge hs
  have hp' := Nat.lt_of_not_ge hp
  let g := Query.induced (S.resolve x hs' hp') f
  have he := h.expand x hs' hp' g
  have hr (y : L.Proposed a b x) := S.resolution_price h x hs' hp' y f
  rw [Query.requests_substitute, Query.localCost_substitute]
  constructor
  · apply le_trans (Query.flatMap_length_le _ _ 1 (fun y _ => (hr y).1))
    simpa only [Nat.mul_one] using he.1
  · apply large_price hp'
    exact Nat.add_le_add he.2 (le_trans
      (Query.map_sum_le _ _ _ (fun y _ => (hr y).2)) (Nat.mul_le_mul_right _ he.1))

theorem cost_bound (h : S.Priced i j e k) (x : Q) :
    (S.driver.solve x).tree.cost ≤ Budget 1 e
      (max k (i + j) + 1 + 1 + 4 * (2 * (i + j))) (L.degree x) L.sc.d :=
  S.driver.cost_bound (S.driver_priced h) x

/-- Local correctness of the small routines and one large expansion. The
last clause assumes correctness only for answers used by that dialogue. -/
structure Correct (ok : ∀ x, Reply x → Prop) : Prop where
  trivial (x : Q) (hs : L.degree x ≤ 1) : ok x (S.trivial x hs).1
  small (x : Q) (hs : L.degree x ≤ L.smallLimit a b) : ok x (S.small x hs).1
  expand (x : Q) (hs : 1 < L.degree x) (hp : L.sc.P < L.degree x + 2)
      (f : ∀ y : L.Proposed a b x, Reply y.val) :
    (∀ y ∈ (S.expand x hs hp).requests f, ok y.val (f y)) →
      ok x ((S.expand x hs hp).run f)

theorem solve_correct {ok : ∀ x, Reply x → Prop} (h : S.Correct ok) (x : Q) :
    ok x (S.driver.solve x).answer := by
  induction he : L.degree x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [Driver.answer_eq]
    unfold driver
    dsimp only
    split
    · exact h.trivial x _
    split
    · exact h.small x _
    rw [Query.run_substitute]
    apply h.expand
    intro y _
    unfold Query.induced resolve
    split
    · rename_i hy
      exact ih (L.degree y.val) (by rw [← he]; exact recursive_lt hy) y.val rfl
    · exact h.small y.val _

end Stage

end GI.Faithful
