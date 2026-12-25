module

public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Model

@[expose] public section

/-!
# Fixed-fuel and early-stop executions agree exactly

The semantic loop stops at the first residual contained in its
denominator. The fixed-fuel machine copies the final tape unchanged
for any remaining rounds. The two computations have identical
ordered generator lists at every column.
-/

noncomputable section

namespace GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.Task

open GI.Height GI.Height.Compute GI.Vector.Affine.Search

section Generic

open GI.Service

variable {G H X : Type} [Group G] [Group H] [Finite H] [Fintype X]
    [DecidableEq X] [DecidableEq G] {π : G →* H} (a : Pricer) (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (hπ : Function.Surjective π)
    (K : Node G (Fintype.card X)) (hK : K.group = π.ker)

theorem first_build : Track.build a D s hs hπ K hK 0 = Track.start D s hs π := by
  rw [Track.build]

theorem next_build (j : ℕ) : Track.build a D s hs hπ K hK (j+1) =
    (Track.build a D s hs hπ K hK j).advance a D hπ K hK := by
  rw [Track.build]

theorem loop_step (k j : ℕ) (r : Track π (Fintype.card X) j) (lo : j ≤ height H)
    (hi : height H ≤ j + (k+1)) :
    letI := (r.entry j).included D K
    Run.loop hπ a D K hK (k+1) j r lo hi =
      if e : (r.entry j).group ≤ K.group then
        ⟨j,le_antisymm lo ((Run.done hπ K hK r).mp e),r⟩
      else
        Run.loop hπ a D K hK k (j+1) (r.advance a D hπ K hK)
          (lt_of_not_ge (mt (Run.done hπ K hK r).mpr e)) (by omega) := by
  rw [Run.loop]

theorem loop_eq (f : ∀ {j : ℕ}, Track π (Fintype.card X) j → Bits)
    (k j : ℕ) (lo : j ≤ height H) (hi : height H ≤ j+k) :
    f (Run.loop hπ a D K hK k j (Track.build a D s hs hπ K hK j) lo hi).track =
      f (Track.build a D s hs hπ K hK (height H)) := by
  let pack := fun i => f (Track.build a D s hs hπ K hK i)
  induction k generalizing j with
  | zero =>
    rw [Run.loop]
    exact congrArg pack (le_antisymm lo hi)
  | succ k ih =>
    rw [loop_step a D hπ K hK k j]
    by_cases e : ((Track.build a D s hs hπ K hK j).entry j).group ≤ K.group
    · rw [dite_eq_left e]
      exact congrArg pack (le_antisymm lo
        ((Run.done hπ K hK (Track.build a D s hs hπ K hK j)).mp e))
    rw [dite_eq_right e]
    have lt : j < height H := lt_of_not_ge
      (mt (Run.done hπ K hK (Track.build a D s hs hπ K hK j)).mpr e)
    have h := ih (j+1) lt (by omega)
    rw [next_build a D s hs hπ K hK j] at h
    exact h

end Generic

variable (x : Task)

def build (j : ℕ) : x.Stage j :=
  Track.build pricer x.v.D x.s x.hs x.onto x.K rfl j

def record {j : ℕ} (r : x.Stage j) := Codec.nat.put j ++ x.columns r

def packed (j : ℕ) := x.record (x.build j)

def index (i : ℕ) := min i (height x.H)

def state (i : ℕ) := x.packed (x.index i)

def fuel := 256 * multiplier * x.v.n

theorem enough : height x.H ≤ x.fuel := by
  rw [fuel,← x.v.size]
  exact Run.fuel x.onto x.v.D

theorem build_zero : x.build 0 = Track.start x.v.D x.s x.hs x.π := by
  exact first_build pricer x.v.D x.s x.hs x.onto x.K rfl

theorem build_step (j : ℕ) :
    x.build (j+1) = (x.build j).advance pricer x.v.D x.onto x.K rfl := by
  exact next_build pricer x.v.D x.s x.hs x.onto x.K rfl j

theorem loop_record (k j : ℕ) (lo : j ≤ height x.H) (hi : height x.H ≤ j + k) :
    x.record (Run.loop x.onto pricer x.v.D x.K rfl k j (x.build j) lo hi).track =
      x.packed (height x.H) := by
  exact loop_eq pricer x.v.D x.s x.hs x.onto x.K rfl x.record k j lo hi

theorem last : x.state x.fuel = x.record x.R.track := by
  rw [state,index,min_eq_right x.enough]
  have h := x.loop_record (256 * multiplier * Fintype.card x.v.X) 0 (Nat.zero_le _)
    (by rw [zero_add]; exact Run.fuel x.onto x.v.D)
  rw [x.build_zero] at h
  exact h.symm

theorem done (i : ℕ) :
    listGroup (((x.build (x.index i)).entry (x.index i)).gens.map x.v.act) ≤
      listGroup (x.k.map x.v.act) ↔ height x.H ≤ i := by
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective x.v.faithful,
    Node.generated,x.hk]
  exact (Run.done x.onto x.K rfl (x.build (x.index i))).trans
    (by rw [index,le_min_iff,and_iff_left le_rfl])

theorem stop (i : ℕ) (h : height x.H ≤ i) : x.state (i+1) = x.state i := by
  rw [state,state,index,index,min_eq_right h,min_eq_right (h.trans (Nat.le_succ _))]

theorem next (i : ℕ) (h : ¬height x.H ≤ i) :
    x.state (i+1) = x.record
      ((x.build (x.index i)).advance pricer x.v.D x.onto x.K rfl) := by
  have hi : x.index (i+1) = x.index i + 1 := by
    rw [index,index,min_eq_left (lt_of_not_ge h),min_eq_left (le_of_not_ge h)]
  rw [state,hi,packed,x.build_step]

end GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.Task
