module

public import GIReduce.Algebra.Finite.Cost.Rows.Refine

@[expose] public section

/-!
# Kernel computation with a separate program for each equation

A request can be embedded into a larger operation set, for example
one supporting both vectors and endomorphisms. Each equation supplies
its own program for evaluating probes on the current rows.
-/

namespace GI.FiniteAlgebra.RowProgram

universe u v w z

variable {K : Type u} {V : Type v} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    {Q : Type w} {R : Q → Type z}

structure Port (K : Type u) (V : Type v) [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] {Q : Type w} {R : Q → Type z} (dst : ∀ q, R q) where
  send : ∀ q : Op K V, Query R (Reply q)
  run : ∀ q, (send q).run dst = service q
  one : ∀ q, ((send q).requests dst).length = 1

def direct : Port K V (service (K := K) (V := V)) where
  send q := .request q
  run _ := rfl
  one _ := rfl

namespace Port

variable {dst : ∀ q, R q} (L : Port K V dst)

def useProbe (test : V → Query R K) : ∀ q : Op K V, Query R (Reply q)
  | .probe _ x => (test x).bind fun k => .done ⟨k⟩
  | q => L.send q

theorem useProbe_spec (f : V → K) (test : V → Query R K) {b : ℕ} (hb : 0 < b)
    (hf : ∀ x, (test x).run dst = f x ∧ ((test x).requests dst).length ≤ b)
    (q : Op K V) (ha : accepts f q) :
    (L.useProbe test q).run dst = service q ∧
      ((L.useProbe test q).requests dst).length ≤ b := by
  cases q with
  | probe g x =>
    change g = f at ha
    subst g
    simp only [useProbe,Query.run_bind,Query.requests_bind,(hf x).1,Query.run,service,
      Query.requests,List.append_nil]
    exact ⟨rfl,(hf x).2⟩
  | _ => exact ⟨L.run _,(L.one _).le.trans hb⟩

variable {ι : Type*} (f : ι → V → K) (test : ι → V → Query R K)

def eliminate (xs : List V) : List ι → Query R (List V)
  | [] => .done xs
  | i :: is =>
    ((project (f i) xs).substitute (L.useProbe (test i))).bind fun ys => eliminate ys is

theorem eliminate_spec (xs : List V) (is : List ι) {b : ℕ} (hb : 0 < b)
    (hf : ∀ i ∈ is, ∀ x, (test i x).run dst = f i x ∧ ((test i x).requests dst).length ≤ b) :
    (L.eliminate f test xs is).run dst = kernelRows xs (is.map f) ∧
    ((L.eliminate f test xs is).requests dst).length ≤ (5*xs.length+3)*is.length*b := by
  induction is generalizing xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i is ih =>
    have hp := (project_uses (f i) xs).replace (L.useProbe (test i)) service dst b
      (L.useProbe_spec (f i) (test i) hb (hf i List.mem_cons_self))
    rw [project_run] at hp
    rw [eliminate,Query.run_bind,Query.requests_bind,hp.1,List.map_cons,kernelRows,
      List.length_append,List.length_cons,Nat.mul_succ,add_mul,add_comm]
    have h := ih (projectRows (f i) xs) (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    rw [projectRows_length] at h
    exact ⟨h.1,Nat.add_le_add h.2 (hp.2.trans (Nat.mul_le_mul_right _ (project_units _ _)))⟩

end Port
end GI.FiniteAlgebra.RowProgram
