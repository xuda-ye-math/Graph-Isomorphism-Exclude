module

public import GIReduce.Table.Fixed.Impose

@[expose] public section

/-!
# Combining alternatives in the acting subgroup

Evaluate each branch once and merge the successful generator cosets
back in H. Compression uses the given faithful numbering of H in G.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d m : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    (call : Fin m → Cmd R r t (Answer H))

def gather : Cmd R r t (Answer H) :=
  .charge (m * (s ^ 2 + 1) * t.measure R ^ r.operation)
    ((Collect.fill none call (List.finRange m)).bind fun a =>
      .done (shrink S.base (GeneratorCoset.merge (List.ofFn a))))

variable (f : Replies R r t)

theorem gather_valid (h : Valid f (S.gather call)) (i : Fin m) : Valid f (call i) := by
  rw [Valid, gather, Query.requests, Query.requests_bind, Query.requests, List.append_nil,
    Collect.requests] at h
  exact fun q hq => h q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)

theorem gather_exact (U : Fin m → Set H) (hu : TernaryClosed (⋃ i, U i))
    (hc : ∀ i, Valid f (call i) → Exact ((call i).run f) (U i))
    (h : Valid f (S.gather call)) : Exact ((S.gather call).run f) (⋃ i, U i) := by
  let a := (Collect.fill none call (List.finRange m)).run f
  have he (i : Fin m) : (GeneratorCoset.interpret (a i)).solutions = U i := by
    rw [show a i = _ from Collect.at_index none call f _ (List.mem_finRange i)]
    exact hc _ (S.gather_valid call f h i)
  have hm : (⋃ b ∈ List.ofFn a, (GeneratorCoset.interpret b).solutions) = ⋃ i, U i := by
    ext g
    rw [Set.mem_iUnion₂, Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz, hg⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨i, he i ▸ hg⟩
    · rintro ⟨i, hg⟩
      exact ⟨a i, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i).symm ▸ hg⟩
  rw [gather, Query.run, Query.run_bind, Query.run, Exact, shrink_exact]
  exact (GeneratorCoset.merge_correct _ (hm.symm ▸ hu)).trans hm

theorem gather_compact : Compact s ((S.gather call).run f) := by
  rw [gather, Query.run, Query.run_bind, Query.run]
  exact shrink_compact _ _

theorem gather_within {b : Query.Limits}
    (hc : ∀ i, Query.Within (fun q => q.val.measure R) f (call i) b) :
    Query.Within (fun q => q.val.measure R) f (S.gather call)
      ⟨m * (s ^ 2 + 1) * t.measure R ^ r.operation + m * b.work, m * b.calls, b.bits⟩ := by
  have h := Collect.within none call f (List.finRange m)
    (size := fun q => q.val.measure R) (b := b) (fun i _ => hc i)
  rw [List.length_finRange] at h
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact h

end GI.Tables.Fixed.Scope
