module

public import GIReduce.Table.Label.Names
public import GIReduce.Table.Label.Tabulate

@[expose] public section

/-!
# Running an intermediate-subgroup step

Compute the fiber table once before solving the grouped problem.
Subgroup tests use the named generators on the same faithful domain
throughout. The local charge covers constructing the fiber lists,
looking up their representatives, and assembling the table.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    {M K N : Subgroup H}
    {L : Side H I} {B : Side H J} {T : I → J → Set H} {c : Grid H I J}

theorem Agrees.fiber (h : Agrees L B c T) (N : Subgroup H) [DecidablePred (· ∈ N)] (i : I) (j : J) :
    Agrees (L.fiber N i) (B.fiber N j) c T :=
  fun _ hi _ hj => h _ (List.mem_filter.mp hi).1 _ (List.mem_filter.mp hj).1

theorem Sound.fiber (h : Sound M K L B T) (N : Subgroup H) [DecidablePred (· ∈ N)] (i : I) (j : J) :
    Sound M N (L.fiber N i) (B.fiber N j) T :=
  ⟨L.fiber_distinct N h.left _, B.fiber_distinct N h.right _, L.fiber_common N _, B.fiber_common N _,
    h.rect, fiber_moves _ _ _ _ h.moves _ _⟩

theorem Sound.groups (h : Sound M K L B T) [DecidablePred (· ∈ N)] (hn : M ≤ N) :
    Sound N K (L.groups N) (B.groups N) (grouped L B T N) :=
  ⟨L.groups_distinct N, B.groups_distinct N, L.groups_common N h.source, B.groups_common N h.target,
    grouped_rectangle _ _ _ _ h.rect, grouped_moves _ _ _ _ hn h.moves⟩

variable (S : Scope R H) (n : Name N) (low high : Worker R r t H I J)
    (L : Side H I) (B : Side H J)

def groupUnits (s : ℕ) :=
  (L.rows.length + B.rows.length + 1) ^ 4 * (n.gens.length + 1) * (s ^ 2 + 1)

variable [DecidableEq I] [DecidableEq J]

def groupStep : Worker R r t H I J := fun L B c =>
  letI := n.member S
  .charge (groupUnits n L B s * t.measure R ^ r.operation)
    ((tabulate (L.groups N) (B.groups N) (fun i j => low (L.fiber N i) (B.fiber N j) c)).bind
      (high (L.groups N) (B.groups N)))

variable (f : Replies R r t)

theorem groupStep_correct (hn : M ≤ N) (hl : Worker.Correct f low M N)
    (hh : Worker.Correct f high N K) : Worker.Correct f (groupStep S n low high) M K := by
  intro L B c T h ha hv
  let := n.member S
  rw [Valid, groupStep, Query.requests] at hv
  have hb := (valid_bind f _ _).mp hv
  rw [groupStep, Query.run, Query.run_bind, ← grouping L B T N hn h.moves]
  exact hh _ _ _ _ (h.groups hn)
    (tabulate_exact _ _ _ f _ (fun i _ j _ => hl _ _ _ _ (h.fiber N i j) (ha.fiber N i j))
      hb.1) hb.2

theorem groupStep_compact (hh : Worker.CompactAnswers f high) :
    Worker.CompactAnswers f (groupStep S n low high) := by
  intro L B c
  rw [groupStep, Query.run, Query.run_bind]
  exact hh _ _ _

end GI.Tables.Label
