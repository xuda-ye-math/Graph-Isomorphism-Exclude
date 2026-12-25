module

public import GIReduce.Table.Label.Group
public import GIReduce.Table.Label.Alternatives

@[expose] public section

/-!
# Running a refinement step

Materialize the fragment table once. Fix its first source row and try
one representative of each target class, passing a restriction of that
same table to the child program. An empty source has no distinguished
fragment and is treated separately.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    {M K P Q : Subgroup H} {L : Side H I} {B : Side H J} {T : I → J → Set H}
    (S : Scope R H) (hd : 1 ≤ d) (e : Refinement M K P Q)

theorem Sound.fragments (h : Sound M K L B T) :
    Sound P K (L.fragments e.reps) (B.fragments e.reps) (refined L B T P) :=
  ⟨L.fragments_distinct e.valid h.left, B.fragments_distinct e.valid h.right,
    L.fragments_common e.valid e.le h.source, B.fragments_common e.valid e.le h.target,
    refined_rectangle _ _ _ _ h.rect, refined_moves _ _ _ _ _⟩

theorem empty_exact (h : Sound M K L B T) (he : (L.fragments e.reps).rows = []) :
    Exact (if B.rows.isEmpty then Orbit.start S.base else none) (Match L B T) := by
  have h0 := List.length_eq_zero_iff.mpr he
  rw [L.fragments_length] at h0
  have hl := List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp h0).resolve_right
    (Nat.ne_of_gt e.valid.positive))
  split
  · rename_i hb
    rw [match_empty L B T hl (List.isEmpty_iff.mp hb), Exact]
    exact Set.eq_univ_of_forall (Orbit.start_exact _)
  · rename_i hb
    have hn : L.rows.length ≠ B.rows.length := by
      rw [hl, List.length_nil, ne_comm]
      exact fun he => hb (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp he))
    rw [mismatch h.left h.right h.moves hn]
    rfl

def refineUnits (L : Side H I) (B : Side H J) (s : ℕ) :=
  ((L.fragments e.reps).rows.length + (B.fragments e.reps).rows.length + 1) ^ 4 *
    (e.lower.gens.length + e.upper.gens.length + 1) * (s ^ 2 + 1)

variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
    (child : Worker R r t H (I × H) (J × H))

def refineStep : Worker R r t H I J := fun L B c =>
  letI := e.upper.member S
  .charge (refineUnits e L B s * t.measure R ^ r.operation)
    (match (L.fragments e.reps).rows with
     | [] => .done (if B.rows.isEmpty then Orbit.start S.base else none)
     | u :: _ =>
       (tabulate (L.fragments e.reps) (B.fragments e.reps) (e.lower.cell S r t hd L B c)).bind
         fun grid => alternatives S (targets B Q e.reps) fun v =>
           child ((L.fragments e.reps).fiber Q u) ((B.fragments e.reps).fiber Q v) grid)

variable (f : Replies R r t)

theorem refineStep_correct (hc : Worker.Correct f child P Q) :
    Worker.Correct f (refineStep S hd e child) M K := by
  intro L B c T h ha hv
  let := e.upper.member S
  rw [Valid, refineStep, Query.requests] at hv
  rw [refineStep, Query.run]
  cases he : (L.fragments e.reps).rows with
  | nil => exact empty_exact S e h he
  | cons u l =>
    rw [he] at hv
    have hu : u ∈ (L.fragments e.reps).rows := by rw [he]; exact List.mem_cons_self
    have hb := (valid_bind f _ _).mp hv
    have ht := tabulate_exact (L.fragments e.reps) (B.fragments e.reps)
      (e.lower.cell S r t hd L B c) f (refined L B T P)
      (fun x hx y hy => e.lower.cell_exact S r t hd L B c x y f T
        (ha _ (List.mem_product.mp hx).1 _ (List.mem_product.mp hy).1)) hb.1
    rw [Query.run_bind, ← split L B T e.valid e.le e.next e.reach h.source h.target hu h.moves]
    exact alternatives_exact _ _ _ _ _
      (branches_closed _ _ _ e.valid e.le e.next e.reach h.source h.target hu h.moves h.rect)
      (fun v _ => hc _ _ _ _ ((h.fragments e).fiber Q u v) (ht.fiber Q u v)) hb.2

theorem refineStep_compact : Worker.CompactAnswers f (refineStep S hd e child) := by
  intro L B c
  rw [refineStep, Query.run]
  cases (L.fragments e.reps).rows with
  | nil =>
    rw [Query.run]
    split
    · exact shrink_compact _ _
    · exact fun _ h => by contradiction
  | cons u l =>
    rw [Query.run_bind]
    exact alternatives_compact _ _ _ _

end GI.Tables.Label
