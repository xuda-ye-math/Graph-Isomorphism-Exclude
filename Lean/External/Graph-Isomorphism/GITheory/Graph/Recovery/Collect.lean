module

public import GITheory.Graph.Recovery.Chain
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# List extraction from the two stabilizer chains

Read trials in row order. Failed trials contribute no element.
A positive graph comparison is never needed for either self comparison.
-/

namespace GI.Recovery

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

abbrev Trials (n : ℕ) := Fin n → Fin n → Option (Equiv.Perm (Fin n))

def collect (t : Trials n) : List (Equiv.Perm (Fin n)) :=
  (List.finRange n).flatMap fun i => (List.finRange n).filterMap (t i)

theorem mem_collect {g : Equiv.Perm (Fin n)} {t : Trials n} :
    g ∈ collect t ↔ ∃ i y, t i y = some g := by
  simp [collect]

theorem collect_length (t : Trials n) : (collect t).length ≤ n * n := by
  have bound (l : List (Fin n)) :
      (l.flatMap fun i => (List.finRange n).filterMap (t i)).length ≤ l.length * n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have h := List.length_filterMap_le (f := t i) (l := List.finRange n)
      rw [List.length_finRange] at h
      omega
  simpa [collect] using bound (List.finRange n)

theorem ExactTrials.collect_eq {t : Trials n} (ht : ExactTrials G t) :
    Subgroup.closure {g | g ∈ collect t} = autGroup G := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    obtain ⟨i,y,he⟩ := mem_collect.mp hg
    have h := ht i y
    rw [he] at h
    exact h.1
  · exact ht.generate _ fun i y _ he => Subgroup.subset_closure (mem_collect.mpr ⟨i,y,he⟩)

theorem ExactTrials.generates {t : Trials n} (ht : ExactTrials G t) :
    GeneratesAut G (collect t) := by
  refine ⟨(collect_length t).trans ?_,fun σ => ?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · rw [ht.collect_eq]
    rfl

theorem assemble {a : Option (Equiv.Perm (Fin n))} {t u : Trials n}
    (cross : Correct G H a) (left : ExactTrials G t) (right : ExactTrials H u) :
    FullCorrect G H (a,collect t,collect u) :=
  ⟨cross, left.generates, right.generates⟩

end GI.Recovery
