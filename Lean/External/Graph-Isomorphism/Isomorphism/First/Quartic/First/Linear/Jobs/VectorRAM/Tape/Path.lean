module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-!
# A bounded sequence of interrupted stack transitions

The semantic trace records only complete states and the script
consumed by each transition. A bound on the number of transitions
and a separate bound on the length of every state suffice to use the
uniform fold. In particular we do not enumerate semantic states.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

abbrev Relation := Bits → Script → Bits → Prop

inductive Path (R : Relation) (B : ℕ) : Bits → Script → Bits → ℕ → Prop where
  | stop {u} (hu : u.length ≤ B) : Path R B u [] u 0
  | step {u v w l r n} (hu : u.length ≤ B) (move : R u l v)
      (after : Path R B v r w n) : Path R B u (l ++ r) w (n+1)

namespace Path

variable {R : Relation} {A B m n : ℕ} {u v w : Bits} {l r : Script}

theorem once (hu : u.length ≤ B) (mv : R u l v) (hv : v.length ≤ B) :
    Path R B u l v 1 := by
  simpa only [List.append_nil] using Path.step hu mv (Path.stop hv)

theorem append (a : Path R B u l v n) (b : Path R B v r w m) :
    Path R B u (l ++ r) w (n+m) := by
  induction a with
  | stop => simpa only [List.nil_append,Nat.zero_add] using b
  | step hu mv _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    exact .step hu mv (ih b)

theorem enlarge (a : Path R A u l v n) (h : A ≤ B) :
    Path R B u l v n := by
  induction a with
  | stop hu => exact .stop (hu.trans h)
  | step hu mv _ ih => exact .step (hu.trans h) mv ih

theorem finish (a : Path R B u l v n) : v.length ≤ B := by
  induction a with
  | stop hu => exact hu
  | step _ _ _ ih => exact ih

theorem pad (a : Path R B u l v n) (stay : R v [] v) (hn : n ≤ m) :
    Path R B u l v m := by
  induction hn with
  | refl => exact a
  | step _ ih =>
    simpa only [List.append_nil] using ih.append (once a.finish stay a.finish)

def prepend {X : Type} (x : X) (f : ℕ → X) : ℕ → X
  | 0 => x
  | j+1 => f j

theorem sequence (a : Path R B u l v n) :
    ∃ (s : ℕ → Bits) (f : ℕ → Script),
      s 0 = u ∧ s n = v ∧ (List.finRange n).flatMap (fun j => f j.val) = l ∧
      (∀ j < n, R (s j) (f j) (s (j+1))) ∧
      (∀ j ≤ n, (s j).length ≤ B) := by
  induction a with
  | @stop u hu =>
    refine ⟨fun _ => u,fun _ => [],rfl,rfl,?_,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => hu⟩
    simp
  | @step u v w l r n hu mv _ ih =>
    obtain ⟨s,f,hs,he,hf,go,short⟩ := ih
    refine ⟨prepend u s,prepend l f,rfl,he,?_,?_,?_⟩
    · rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
      exact congrArg (List.append l) hf
    · intro j hj
      cases j with
      | zero =>
        change R u l (s 0)
        rw [hs]
        exact mv
      | succ j => exact go j (Nat.lt_of_succ_lt_succ hj)
    · intro j hj
      cases j with
      | zero => exact hu
      | succ j => exact short j (Nat.le_of_succ_le_succ hj)

end Path

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

