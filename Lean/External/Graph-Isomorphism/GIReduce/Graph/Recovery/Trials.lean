module

public import GIReduce.Graph.Recovery.Degree
public import GITheory.Graph.Recovery.Collect

@[expose] public section

/-!
# From uncolored graph comparisons to stabilizer representatives

At level i the positions through i are marked in order. The target
swaps i with y. For y below i no comparison is needed.
-/

namespace GI.Recovery
open Gadget

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {i y : Fin n}

def source (i : Fin n) : Fin (i.val + 1) ↪ Fin n where
  toFun k := ⟨k.val, Nat.lt_of_lt_of_le k.isLt i.isLt⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)

def target (i y : Fin n) : Fin (i.val + 1) ↪ Fin n :=
  (source i).trans (Equiv.swap i y).toEmbedding

theorem target_early (h : i ≤ y) (k : Fin (i.val + 1)) (hk : k.val < i.val) :
    target i y k = source i k := by
  have he : source i k < i := hk
  exact Equiv.swap_apply_of_ne_of_ne he.ne (he.trans_le h).ne

theorem target_last (i y : Fin n) : target i y (Fin.last i.val) = y :=
  Equiv.swap_apply_left i y

theorem trial_iff (h : i ≤ y) (p : Equiv.Perm (Fin n)) :
    Trial G i y p ↔ Correct G G (some p) ∧ ∀ k, p (source i k) = target i y k := by
  constructor
  · rintro ⟨ha,hf,hp⟩
    refine ⟨ha,fun k => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with lt | eq
    · exact (hf _ lt).trans (target_early h k lt).symm
    · rw [show k = Fin.last i.val from Fin.ext eq, target_last]
      exact hp
  · rintro ⟨ha,mark⟩
    refine ⟨ha,?_, (mark (Fin.last i.val)).trans (target_last i y)⟩
    intro x hx
    let k : Fin (i.val + 1) := ⟨x.val, Nat.lt_succ_of_lt hx⟩
    exact (mark k).trans (target_early h k hx)

theorem feasible_iff (h : i ≤ y) :
    Nonempty (numbered G (source i) ≃g numbered G (target i y)) ↔ ∃ p, Trial G i y p := by
  rw [transfer_iff, marked_iff]
  exact exists_congr fun p => (trial_iff h p).symm

/-- A successful call includes the actual permutation supplied by the solver. -/
abbrev Reply (G : SimpleGraph (Fin n)) (i y : Fin n) :=
  {a // Correct (numbered G (source i)) (numbered G (target i y)) a}

def read (a : Reply G i y) : Option (Equiv.Perm (Fin n)) :=
  match a with
  | ⟨none,_⟩ => none
  | ⟨some _,hp⟩ => some (restrict (transfer (isoOfCorrect hp)))

abbrev Replies (G : SimpleGraph (Fin n)) := ∀ i y : Fin n, i ≤ y → Reply G i y

def table (a : Replies G) : Trials n :=
  fun i y => if h : i ≤ y then read (a i y h) else none

theorem table_exact (a : Replies G) : ExactTrials G (table a) := by
  intro i y
  unfold table
  by_cases h : i ≤ y
  · rw [dite_eq_left h]
    generalize a i y h = r
    rcases r with ⟨_ | p, hp⟩
    · exact fun hex => hp ((feasible_iff h).mpr hex)
    · let e := transfer (isoOfCorrect hp)
      exact (trial_iff h _).mpr ⟨restrict_correct e, restrict_marks e⟩
  · rw [dite_eq_right h]
    rintro ⟨p,_,hf,hp⟩
    exact h (hp ▸ hf.image_ge)

def recover (a : Replies G) := collect (table a)

theorem recover_generates (a : Replies G) : GeneratesAut G (recover a) :=
  (table_exact a).generates

theorem recover_full {p : Option (Equiv.Perm (Fin n))}
    (h : Correct G H p) (a : Replies G) (b : Replies H) :
    FullCorrect G H (p, recover a, recover b) :=
  assemble h (table_exact a) (table_exact b)

end GI.Recovery
