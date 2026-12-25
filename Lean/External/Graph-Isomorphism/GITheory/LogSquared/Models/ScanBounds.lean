module

public import GITheory.LogSquared.Models.Scan

@[expose] public section

/-!
# Bounding the entire ordered list of model tests, including rejections
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode

variable {n : ℕ} [DecidableEq T]

def block (j : Trial n) : List (Answer n) :=
  have : Fact j.val.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero j.val.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build j.val.p j.val.a
  (tags (elements j.val.p j.val.a) j.val).map (fun t => ⟨j,t⟩)

def testAnswer (u : List T) (a : Answer u.length) : Bool :=
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  accepts u (elements a.1.val.p a.1.val.a) a.1.val a.2

def roster (n : ℕ) := (parameters n).attach.flatMap block

theorem attempt_eq (u : List T) (j : Trial u.length) :
    attempt u j = (block j).find? (testAnswer u) := by
  rw [block, List.find?_map]
  rfl

theorem scan_eq (u : List T) : scan u = (roster u.length).find? (testAnswer u) := by
  unfold scan roster
  generalize (parameters u.length).attach = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.findSome?_cons,List.flatMap_cons,List.find?_append,attempt_eq,ih]
    cases (block j).find? (testAnswer u) <;> rfl

theorem block_length (j : Trial n) : (block j).length ≤ 3+n^64 := by
  have : Fact j.val.p.Prime := ⟨j.fits.2.1⟩
  have : NeZero j.val.a := ⟨Nat.ne_of_gt j.fits.2.2.1⟩
  let _ := build j.val.p j.val.a
  rw [block,List.length_map]
  exact tags_count j.fits _ (size _ _)

theorem roster_length (n : ℕ) :
    (roster n).length ≤ (n^64+1)*((n^64+1)*(n^64+1))*(3+n^64) := by
  refine (batch_size _ _ (fun j _ => block_length j)).trans ?_
  rw [List.length_attach]
  have hw : width n + 1 ≤ n^64 + 1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  exact Nat.mul_le_mul_right _ ((parameter_count n).trans
    (Nat.mul_le_mul hw (Nat.mul_le_mul_left _ hw)))

end GI.LogSquared.Models

