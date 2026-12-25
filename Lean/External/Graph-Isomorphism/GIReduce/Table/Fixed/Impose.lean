module

public import GIReduce.Table.Fixed.Scope

@[expose] public section

/-!
# Conjunction on a fixed subgroup

Include the subgroup as an explicit first operand. This handles the
empty conjunction and ensures the answer lies in the image where the
inverse of the embedding is defined. All calls use a single block.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (l : List (Answer H))

def operands := (Orbit.start S.base :: l).map S.send

theorem operands_exact : Listed.all (S.operands l) = S.embed '' Listed.all l := by
  ext g
  constructor
  · intro hg
    have ha := hg (S.send (Orbit.start S.base))
      (List.mem_map_of_mem (List.mem_cons_self ..))
    rw [S.send_exact] at ha
    obtain ⟨x, _, rfl⟩ := ha
    refine ⟨x, fun z hz => ?_, rfl⟩
    have h := hg (S.send z) (List.mem_map_of_mem (List.mem_cons_of_mem _ hz))
    rw [S.send_exact] at h
    obtain ⟨a, ha, ea⟩ := h
    exact S.inverse.injective ea ▸ ha
  · rintro ⟨x, hx, rfl⟩ y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [S.send_exact]
    refine ⟨x, ?_, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Orbit.start_exact _ _
    · exact hx _ hz

theorem operands_compact (hl : ∀ z ∈ l, Compact s z) : ∀ z ∈ S.operands l, Compact s z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  apply S.send_compact
  rcases List.mem_cons.mp hy with rfl | hy
  · exact shrink_compact S.base (some (Tables.Input.whole S.base))
  · exact hl _ hy

def impose : Cmd R r t (Answer H) :=
  .charge ((l.length + 2) * (s ^ 2 + 1) * t.measure R ^ r.operation)
    ((Listed.conjunction R r t hd (S.operands l)).bind fun z => .done (S.read z))

variable (f : Replies R r t)

theorem impose_exact (h : Valid f (S.impose r t hd l)) :
    Exact ((S.impose r t hd l).run f) (Listed.all l) := by
  rw [Valid, impose, Query.requests, Query.requests_bind, Query.requests, List.append_nil] at h
  rw [impose, Query.run, Query.run_bind, Query.run]
  apply S.read_image
  rw [← S.operands_exact]
  exact Listed.conjunction_exact _ _ _ _ _ _ h

theorem impose_compact : Compact s ((S.impose r t hd l).run f) := by
  rw [impose, Query.run, Query.run_bind, Query.run]
  exact S.read_compact (Listed.conjunction_compact _ _ _ _ _ _)

theorem impose_within (hl : ∀ z ∈ l, Compact s z) :
    Query.Within (fun q => q.val.measure R) f (S.impose r t hd l)
      ⟨(l.length + 2) * (s ^ 2 + 1) * t.measure R ^ r.operation +
        (l.length + 2) * t.measure R ^ (15 + r.operation),
        l.length + 1, t.measure R ^ 13⟩ := by
  have h := Listed.conjunction_within R r t hd f _ (S.operands_compact l hl)
  rw [show (S.operands l).length = l.length + 1 by
    rw [operands, List.length_map, List.length_cons]] at h
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact h

end GI.Tables.Fixed.Scope
