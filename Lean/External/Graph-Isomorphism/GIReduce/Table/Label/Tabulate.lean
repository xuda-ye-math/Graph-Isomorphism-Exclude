module

public import GIReduce.Table.Label.Worker

@[expose] public section

/-!
# Evaluating rectangular subtables

Each listed pair is visited once per occurrence. An unlisted cell has
the empty default even if the corresponding program would answer
incorrectly. The cost sums variable weights over the visited pairs.
-/

namespace GI.Tables.Collect

variable {Q I α : Type} [DecidableEq I] {A : Q → Type} (initial : α)
    (call : I → Query A α) (f : ∀ q, A q)

theorem outside (is : List I) {i : I} (h : i ∉ is) :
    (fill initial call is).run f i = initial := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    rw [fill, Query.run_bind, Query.run_bind, Query.run, Function.update_of_ne,
      ih (fun hi => h (List.mem_cons_of_mem j hi))]
    exact fun he => h (List.mem_cons.mpr (.inl he))

theorem weighted {size : Q → ℕ} {C bits : ℕ} (is : List I) (w : I → ℕ)
    (h : ∀ i ∈ is, Query.Within size f (call i) ⟨C * w i, C * w i, bits⟩) :
    Query.Within size f (fill initial call is)
      ⟨C * (is.map w).sum, C * (is.map w).sum, bits⟩ := by
  rw [Query.Within, localCost, requests, List.length_flatMap, ← Label.Side.sum_scale]
  refine ⟨List.sum_le_sum (f := fun i => (call i).localCost f) (g := fun i => C * w i)
      (fun i hi => (h i hi).1),
    List.sum_le_sum (f := fun i => ((call i).requests f).length) (g := fun i => C * w i)
      (fun i hi => (h i hi).2.1), ?_⟩
  intro q hq
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
  exact (h i hi).2.2 q hq

end GI.Tables.Collect

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    [DecidableEq I] [DecidableEq J]
    (L : Side H I) (B : Side H J) (cell : I → J → Cmd R r t (Answer H))

def tabulate : Cmd R r t (Grid H I J) :=
  (Collect.fill none (fun p => cell p.1 p.2) (L.rows ×ˢ B.rows)).bind fun a =>
    .done (fun i j => a (i,j))

variable (f : Replies R r t)

theorem tabulate_exact (T : I → J → Set H)
    (hx : ∀ i ∈ L.rows, ∀ j ∈ B.rows, Valid f (cell i j) → Exact ((cell i j).run f) (T i j))
    (h : Valid f (tabulate L B cell)) :
    Agrees L B ((tabulate L B cell).run f) T := by
  rw [Valid, tabulate, Query.requests_bind, Query.requests, List.append_nil, Collect.requests] at h
  intro i hi j hj
  have hm : (i,j) ∈ L.rows ×ˢ B.rows := List.mem_product.mpr ⟨hi,hj⟩
  rw [values, tabulate, Query.run_bind, Query.run, Collect.at_index _ _ _ _ hm]
  exact hx i hi j hj fun q hq => h q (List.mem_flatMap.mpr ⟨(i,j),hm,hq⟩)

omit [Group H]
theorem tabulate_small
    (hc : ∀ i ∈ L.rows, ∀ j ∈ B.rows, Compact s ((cell i j).run f)) :
    Small s ((tabulate L B cell).run f) := by
  intro i j
  rw [tabulate, Query.run_bind, Query.run]
  by_cases h : (i,j) ∈ L.rows ×ˢ B.rows
  · rw [Collect.at_index _ _ _ _ h]
    exact hc _ (List.mem_product.mp h).1 _ (List.mem_product.mp h).2
  rw [Collect.outside _ _ _ _ h]
  exact fun _ he => by contradiction

theorem tabulate_weighted {C bits : ℕ} (w : I × J → ℕ)
    (h : ∀ i ∈ L.rows, ∀ j ∈ B.rows, Query.Within (fun q => q.val.measure R) f (cell i j)
      ⟨C * w (i,j), C * w (i,j), bits⟩) :
    Query.Within (fun q => q.val.measure R) f (tabulate L B cell)
      ⟨C * ((L.rows ×ˢ B.rows).map w).sum, C * ((L.rows ×ˢ B.rows).map w).sum, bits⟩ := by
  rw [Query.Within, tabulate, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact Collect.weighted none (fun p => cell p.1 p.2) f _ w
    (fun _ hp => h _ (List.mem_product.mp hp).1 _ (List.mem_product.mp hp).2)

theorem tabulate_within {b : Query.Limits}
    (h : ∀ i ∈ L.rows, ∀ j ∈ B.rows, Query.Within (fun q => q.val.measure R) f (cell i j) b) :
    Query.Within (fun q => q.val.measure R) f (tabulate L B cell)
      ⟨L.area B * b.work, L.area B * b.calls, b.bits⟩ := by
  have he := Collect.within none (fun p => cell p.1 p.2) f (L.rows ×ˢ B.rows)
    (size := fun q => q.val.measure R) (b := b)
    (fun _ hp => h _ (List.mem_product.mp hp).1 _ (List.mem_product.mp hp).2)
  rw [List.length_product] at he
  rw [Query.Within, tabulate, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact he

end GI.Tables.Label
