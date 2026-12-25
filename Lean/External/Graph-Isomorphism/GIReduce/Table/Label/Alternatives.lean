module

public import GIReduce.Table.Label.Tabulate

@[expose] public section

/-!
# Weighted aggregation over a list of target representatives

The answer is the union when the latter is ternary closed. The price
of the gather operation is linear in the number of alternatives in
addition to the sum of the costs of the individual branches.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    (S : Scope R H) (l : List I) (call : I → Cmd R r t (Answer H))

def alternatives : Cmd R r t (Answer H) := S.gather (fun i => call (l.get i))

variable (f : Replies R r t)

theorem alternatives_exact (T : I → Set H) (h : TernaryClosed (⋃ i ∈ l, T i))
    (hc : ∀ i ∈ l, Valid f (call i) → Exact ((call i).run f) (T i))
    (hv : Valid f (alternatives S l call)) :
    Exact ((alternatives S l call).run f) (⋃ i ∈ l, T i) := by
  have he : (⋃ i ∈ l, T i) = ⋃ i, T (l.get i) := by
    ext g
    rw [Set.mem_iUnion₂, Set.mem_iUnion]
    constructor
    · rintro ⟨x,hx,hg⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,hg⟩
    · rintro ⟨i,hg⟩
      exact ⟨_,List.get_mem l i,hg⟩
  rw [he] at h ⊢
  exact S.gather_exact _ _ _ h (fun i => hc _ (List.get_mem l i)) hv

theorem alternatives_compact : Compact s ((alternatives S l call).run f) :=
  S.gather_compact _ _

theorem alternatives_weighted {C bits : ℕ} (w : I → ℕ)
    (h : ∀ i ∈ l, Query.Within (fun q => q.val.measure R) f (call i)
      ⟨C * w i, C * w i, bits⟩) :
    Query.Within (fun q => q.val.measure R) f (alternatives S l call)
      ⟨l.length * (s ^ 2 + 1) * t.measure R ^ r.operation + C * (l.map w).sum,
       C * (l.map w).sum, bits⟩ := by
  have hc := Collect.weighted none (fun i => call (l.get i)) f
    (size := fun q => q.val.measure R) (C := C) (bits := bits)
    (List.finRange l.length) (w ∘ l.get) (fun i _ => h _ (List.get_mem l i))
  rw [← List.map_map, List.map_get_finRange] at hc
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact hc

end GI.Tables.Label
