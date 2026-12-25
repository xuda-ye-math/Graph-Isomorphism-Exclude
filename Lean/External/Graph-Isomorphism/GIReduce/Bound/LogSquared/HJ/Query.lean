module

public import GIReduce.Bound.Window.Dimensions
public import GITheory.Group.Sift
public import GIReduce.Bound.LogSquared.HJ.Signature

@[expose] public section

/-!
# The generated string query for a full window

The input coset is shift times the supplied group. Pull the target back
along the shift, leaving the source and hence its stabilizer unchanged.
The class parameter max 6 n covers every subgroup of the ambient symmetric
group. The chosen generating list is supplied explicitly by the caller.
-/

namespace GI.Faithful.Window.HJ

open Cited Lang

variable (q : Task)

def rank (n : ℕ) := max 6 n

theorem rank_ok (n : ℕ) (G : Subgroup (Perm n)) : Degree.GammaHat (rank n) G :=
  Degree.GammaHat.mono (le_max_right _ _) ((Degree.gammaHat_perm n).subgroup G)

def src (i : Fin q.n) := (q.mark i).toNat

def tgt (i : Fin q.n) := src q (q.shift i)

theorem colours (i : Fin q.n) : src q i < 2*q.n ∧ tgt q i < 2*q.n := by
  unfold tgt src
  have := i.isLt
  cases q.mark i <;> cases q.mark (q.shift i) <;> simp <;> omega

def request (s : List (Perm q.n)) : Val :=
  .list [.nat (rank q.n), state q.n s (src q) (tgt q)]

structure Prepared (s : List (Perm q.n)) : Prop where
  group : gens s = listGroup q.gens
  short : s.length ≤ q.n ^ 2

theorem sift {test : List (Perm q.n) → Perm q.n → Bool} (ht : MembershipSpec test) :
    Prepared q (compressWith test q.gens) := by
  refine ⟨listGroup_compressWith ht _, ?_⟩
  simpa only [Nat.card_fin, sq] using
    compressWith_length (MonoidHom.id (Perm q.n)) Function.injective_id ht q.gens

/-- The direct square has at most twice as many generators as points.
Small domains have a trivial permutation group. -/
def directList := if q.n < 2 then [] else q.gens

theorem direct_ready (h : q.gens.length ≤ 2*q.n) : Prepared q (directList q) := by
  unfold directList
  split
  · rename_i hsmall
    have : Subsingleton (Fin q.n) := ⟨fun i j => Fin.ext (by omega)⟩
    refine ⟨?_, Nat.zero_le _⟩
    apply le_antisymm <;> intro g _ <;> rw [Subsingleton.elim g 1] <;> exact Subgroup.one_mem _
  · rename_i hlarge
    exact ⟨rfl, h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))⟩

theorem square_ready {d : ℕ} (x : Input d) : Prepared (task x) (directList (task x)) :=
  direct_ready _ (task_length x)

theorem unshift {s : List (Perm q.n)} (hs : Prepared q s) (g : Perm q.n) :
    q.shift⁻¹ * g ∈ answers s (src q) (tgt q) ↔
      q.shift⁻¹ * g ∈ listGroup q.gens ∧ q.Matches g := by
  simp [answers, hs.group,
    tgt, src, Task.Matches]
  intro _
  refine forall_congr' fun i => ?_
  cases q.mark i <;> cases q.mark (g i) <;> decide

end GI.Faithful.Window.HJ
