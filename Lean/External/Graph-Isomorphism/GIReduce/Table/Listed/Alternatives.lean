module

public import GIReduce.Table.Listed.Conjunction
public import GIReduce.Table.Collect

@[expose] public section

/-!
# Combining a list of successful alternatives

The branch index type needs no equality test. Positions in the input
list index the returned answers. All successes are merged by generator
operations and recompressed. The proof requires ternary closure of the
entire union and does not assume closure merely from its components.
-/

namespace GI.Tables.Listed

open GI.Faithful

variable {G I : Type} [Group G] {d s : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    (call : I → One.Dialogue r R t) (l : List I)

def array := Collect.fill none (fun i => call (l.get i)) (List.finRange l.length)

def combine (a : Fin l.length → Answer G) : Answer G :=
  shrink R (GeneratorCoset.merge (List.ofFn a))

def alternatives : One.Dialogue r R t :=
  .charge (l.length * (s ^ 2 + 1) * t.measure R ^ r.operation)
    ((array call l).bind fun grid => .done (combine (R := R) l grid))

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem array_at (i : Fin l.length) :
    (array call l).run f i = (call (l.get i)).run f :=
  Collect.at_index none _ _ _ (List.mem_finRange i)

theorem valid_at (h : Orbit.Valid f (alternatives call l)) (i : Fin l.length) :
    Orbit.Valid f (call (l.get i)) := by
  rw [Orbit.Valid, alternatives, Query.requests, Query.requests_bind, Query.requests,
    List.append_nil, array, Collect.requests] at h
  exact fun q hq => h q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)

theorem alternatives_exact (U : I → Set G) (hu : TernaryClosed (⋃ i ∈ l, U i))
    (hc : ∀ i ∈ l, Orbit.Valid f (call i) → Exact ((call i).run f) (U i))
    (h : Orbit.Valid f (alternatives call l)) :
    Exact ((alternatives call l).run f) (⋃ i ∈ l, U i) := by
  let a := (array call l).run f
  have he (i : Fin l.length) : (GeneratorCoset.interpret (a i)).solutions = U (l.get i) := by
    rw [show a i = _ from array_at call l f i]
    exact hc _ (List.get_mem _ _) (valid_at call l f h i)
  have hm : (⋃ b ∈ List.ofFn a, (GeneratorCoset.interpret b).solutions) = ⋃ i ∈ l, U i := by
    ext g
    rw [Set.mem_iUnion₂, Set.mem_iUnion₂]
    constructor
    · rintro ⟨b, hb, hg⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨l.get i, List.get_mem _ _, he i ▸ hg⟩
    · rintro ⟨z, hz, hg⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hz
      exact ⟨a i, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i).symm ▸ hg⟩
  rw [alternatives, Query.run, Query.run_bind, Query.run, combine, Exact, shrink_exact]
  exact (GeneratorCoset.merge_correct _ (hm.symm ▸ hu)).trans hm

theorem alternatives_compact : Compact s ((alternatives call l).run f) := by
  rw [alternatives, Query.run, Query.run_bind, Query.run]
  exact shrink_compact R _

theorem merged_length (z : GeneratorCoset G)
    (hc : ∀ i ∈ l, Compact s ((call i).run f))
    (hz : GeneratorCoset.merge (List.ofFn ((array call l).run f)) = some z) :
    z.generators.length ≤ l.length * (s ^ 2 + 1) := by
  let a := (array call l).run f
  let b := (List.ofFn a).filterMap id
  have hb : b.length ≤ l.length :=
    le_trans (List.length_filterMap_le _ _) List.length_ofFn.le
  have he (w : GeneratorCoset G) (hw : w ∈ b) : w.generators.length ≤ s ^ 2 := by
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hc _ (List.get_mem l i) _ ((array_at call l f i).symm.trans h)
  change GeneratorCoset.mergeSuccesses b = some z at hz
  cases hl : b with
  | nil => rw [hl] at hz; contradiction
  | cons w ws =>
    rw [hl] at hz
    cases Option.some.inj hz
    change (GeneratorCoset.mergeList (w :: ws) w.rep).length ≤ _
    rw [← hl, GeneratorCoset.length_mergeList, Nat.mul_succ]
    exact Nat.add_le_add (le_trans (Query.map_sum_le _ _ _ he)
      (Nat.mul_le_mul_right _ hb)) hb

theorem alternatives_within {b : Query.Limits}
    (hc : ∀ i ∈ l, Query.Within (fun q => q.val.measure R) f (call i) b) :
    Query.Within (fun q => q.val.measure R) f (alternatives call l)
      ⟨l.length * (s ^ 2 + 1) * t.measure R ^ r.operation + l.length * b.work,
        l.length * b.calls, b.bits⟩ := by
  apply Charges.charge
  have h := Collect.within none (fun i => call (l.get i)) f (List.finRange l.length)
    (size := fun q => q.val.measure R) (b := b) (fun i _ => hc _ (List.get_mem _ _))
  rw [List.length_finRange] at h
  rw [Query.Within, Query.requests_bind, Query.requests, List.append_nil,
    Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact h

end GI.Tables.Listed
