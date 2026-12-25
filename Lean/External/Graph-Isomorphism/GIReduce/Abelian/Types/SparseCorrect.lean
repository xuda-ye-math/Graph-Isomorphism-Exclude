module

public import GIReduce.Abelian.Types.SparseDialogue

@[expose] public section

/-!
# Correctness of the sparse comparison dialogue

Only the replies used along the realized branch must solve their
comparisons. The early rejection certifies failure already on the top.
-/

namespace GI.Abelian.Types.Sparse

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {G I : Type*} [Group G]

variable [DecidableEq I] (l : List I) (a : I)

variable (A : ∀ t : I × I, Reply G t)
    (hn : l.Nodup) (hf : ∀ i, i ∈ l)
    {Q : Type*} [Group Q] (π : G →* Q) (act : RightAction Q I)

def Correct (T : Table G I) (out : Option (Grid G I)) : Prop :=
  match out with
  | none => Matches act (fun i j => π '' T i j) = ∅
  | some W => ∀ i j, answers (W i j) = T i j

include hn hf in
theorem scan_exact {T : Table G I} (h : Rectangle T)
    (hA : ∀ t ∈ (scan l a G).requests A, answers (A t) = T t.1 t.2) :
    Correct π act T ((scan l a G).run A) := by
  rw [scan, Query.requests_bind, batch_requests] at hA
  rw [scan, Query.run_bind]
  let F := (batch G (first l a)).run A
  have h₁ (j : I) : answers (F a j) = T a j := by
    have hj := first_mem l a hf j
    rw [show F a j = A (a,j) from batch_get A _ _ _ hj]
    exact hA _ (List.mem_append_left _ hj)
  split
  next he =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨_,hg,_⟩ := hq a
    rw [← h₁,absent (show pick (F a) l = none from he) _ (hf _)] at hg
    exact Set.notMem_empty _ hg
  next b v he =>
    rw [he] at hA
    simp only [Query.requests_bind, batch_requests, Query.requests,List.append_nil] at hA
    rw [Query.run_bind]
    obtain ⟨_,hv⟩ := picked he
    have hu : v.rep ∈ T a b := (h₁ b).le (by
      rw [show F a b = some v from hv]
      exact mem_rightSet_self _ _)
    let M := (batch G (rest l a b)).run A
    have h₂ (i j : I) (hi : i ≠ a) (hj : j ≠ b) : answers (M i j) = T i j := by
      have hij := rest_mem l a hf b i j hi hj
      rw [show M i j = A (i,j) from batch_get A _ _ _ hij]
      exact hA _ (List.mem_append_right _ hij)
    change Correct π act T (finish l a b v.rep (F a) M)
    by_cases hr : ready l a b M = true
    · rw [finish,ite_eq_left hr]
      exact fill_eq l a b v.rep (F a) M hn hf h hu h₁ h₂ hr
    · rw [finish,ite_eq_right hr]
      exact failure l a b v.rep M hn hf h hu h₂ hr π act

include hn hf in
theorem scan_bound (n : ℕ)
    (hA : ∀ t ∈ (scan l a G).requests A, ∀ w, A t = some w → w.generators.length ≤ n)
    {W : Grid G I} (hw : (scan l a G).run A = some W)
    (i j : I) (v : GeneratorCoset G) (hv : W i j = some v) :
    v.generators.length ≤ n := by
  rw [scan,Query.requests_bind,batch_requests] at hA
  rw [scan,Query.run_bind] at hw
  split at hw
  · contradiction
  next b c he =>
    rw [he] at hA
    simp only [Query.requests_bind, batch_requests, Query.requests,List.append_nil] at hA
    rw [Query.run_bind,Query.run,finish] at hw
    split at hw
    · cases Option.some.inj hw
      refine fill_bound _ _ _ _ _ _ hn n ?_ ?_ i j v hv
      · intro k u hu
        have hk := first_mem l a hf k
        rw [batch_get A _ _ _ hk] at hu
        exact hA _ (List.mem_append_left _ hk) u hu
      · intro t k ht hk u hu
        have hm := rest_mem l a hf b t k ht hk
        rw [batch_get A _ _ _ hm] at hu
        exact hA _ (List.mem_append_right _ hm) u hu
    · contradiction

end GI.Abelian.Types.Sparse
