module

public import GIMachine.First.Quartic.Restriction.Request
public import GIMachine.Driver.Stack

@[expose] public section

/-!
# Ordered batches for the recursive operations

Responses are indexed by occurrences of input pairs. In particular the
interface to tabulation does not require a uniqueness assumption.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

variable {M K P Q N : Subgroup H}

def groupInput (l : Name N) :=
  Codec.nat.put p ++ First.Labels.pair (groupData R l) (rect R L B c)

def refineInput (e : Refinement M K P Q) :=
  Codec.nat.put p ++ First.Labels.pair (refineData R e) (rect R L B c)

def responses := (L.rows ×ˢ B.rows).flatMap fun ij => Driver.frame (cell R (c ij.1 ij.2))

def groupJobs (N : Subgroup H) [DecidablePred (· ∈ N)] :=
  ((L.groups N).rows ×ˢ (B.groups N).rows).flatMap fun ij =>
    Driver.frame (rect R (L.fiber N ij.1) (B.fiber N ij.2) c)

def cellJobs (e : Refinement M K P Q) (ambient : Bits) :=
  ((L.fragments e.reps).rows ×ˢ (B.fragments e.reps).rows).flatMap fun uv =>
    Driver.frame (First.Labels.pair ambient (request R L B c e.lower uv.1 uv.2))

def refineJobs (c' : Grid H (I × H) (J × H)) (e : Refinement M K P Q)
    [DecidablePred (· ∈ Q)] (u : I × H) :=
  (targets B Q e.reps).flatMap fun v =>
    Driver.frame (rect R ((L.fragments e.reps).fiber Q u) ((B.fragments e.reps).fiber Q v) c')

variable {G : Type} [Group G] {W : Numbered d p G} {r : Rates} {t : Tables.Input G}
    [DecidableEq I] [DecidableEq J]

theorem responses_tabulate (f : Fixed.Replies W r t)
    (job : I → J → Fixed.Cmd W r t (Answer H)) :
    responses R L B ((tabulate L B job).run f) =
      (L.rows ×ˢ B.rows).flatMap fun ij => Driver.frame (cell R ((job ij.1 ij.2).run f)) := by
  unfold responses
  apply List.flatMap_congr
  rintro ⟨i,j⟩ hij
  rw [tabulate, Query.run_bind, Query.run, Collect.at_index _ _ _ _ hij]

end GI.RAM.First.Quartic.Restriction
