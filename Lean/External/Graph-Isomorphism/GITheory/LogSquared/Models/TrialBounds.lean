module

public import GITheory.LogSquared.Models.ScanBounds

@[expose] public section

/-!
# Counting all relation trials before any early exits
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode

variable [DecidableEq T] {G : Type} [Group G] [DecidableEq G]

theorem volume_mono : Monotone volume := by
  intro a b h
  unfold volume
  gcongr

def relationCount (u : List T) (w : CoverTable G) : ℕ :=
  let _ := w.equal
  (trials u (centralList w.rows)).length

theorem relationCount_le (u : List T) {n : ℕ} (w : CoverTable G) (hw : w.rows.length ≤ n) :
    relationCount u w ≤ volume u.length * volume n := by
  let _ := w.equal
  refine (trials_size u (centralList w.rows)).trans (Nat.mul_le_mul_left _ (volume_mono ?_))
  unfold centralList
  exact (List.dedup_sublist _).length_le.trans (by rw [List.length_map]; exact hw)

variable [DecidableEq F] [Finite F] {b : Parameter}

def tagCount (u : List T) (s : CoverTable F) (b : Parameter) : Tag F b.m → ℕ
  | .sl => relationCount u (special s b.m)
  | .sp => relationCount u (spTable s (b.m/2))
  | .su => relationCount u (suTable s b.m (b.p^(b.a/2)))
  | .quad A => relationCount u (orthogonalTable s A)

theorem tagCount_le (u : List T) (hb : Fits u.length b) (s : CoverTable F)
    (hf : Nat.card F = b.p^b.a) (t : Tag F b.m) :
    tagCount u s b t ≤ volume u.length * volume (u.length^64) := by
  have h : Nat.card F ^ (b.m*b.m) ≤ u.length^64 := by rw [hf]; exact hb.2.2.2
  cases t with
  | sl => exact relationCount_le u _ ((sl_size _).trans h)
  | sp =>
    apply relationCount_le
    refine (subgroup_size _).trans ?_
    rw [Nat.card_sum,Nat.card_fin]
    have hm : b.m/2+b.m/2 ≤ b.m := by omega
    exact (Nat.pow_le_pow_right (Nat.card_pos) (Nat.mul_le_mul hm hm)).trans h
  | su =>
    apply relationCount_le
    exact (subgroup_size _).trans (by rw [Nat.card_fin]; exact h)
  | quad A =>
    apply relationCount_le
    exact (subgroup_size _).trans (by rw [Nat.card_fin]; exact h)

def countAt (u : List T) (a : Answer u.length) : ℕ :=
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  tagCount u (elements a.1.val.p a.1.val.a) a.1.val a.2

theorem countAt_le (u : List T) (a : Answer u.length) :
    countAt u a ≤ volume u.length * volume (u.length^64) := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  exact tagCount_le u a.1.fits _ (size _ _) a.2

/-- This counts relations, not the time spent closing or testing them. -/
theorem all_relations (u : List T) :
    let n := u.length
    ((roster n).map (countAt u)).sum ≤
      (n^64+1)*((n^64+1)*(n^64+1))*(3+n^64)*(volume n * volume (n^64)) := by
  dsimp only
  refine le_trans ?_ (Nat.mul_le_mul_right _ (roster_length u.length))
  generalize roster u.length = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (countAt_le _ _)

end GI.LogSquared.Models

