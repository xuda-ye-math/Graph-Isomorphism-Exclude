module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Project
public import GIReduce.Vector.Affine.Assembly.Nonprincipal

@[expose] public section

/-!
# Comparing the projected and original local services

The same successful bounded traversal yields the same ordered list
regardless of the cap. Thus the regular branch of the direct service
even agrees on ordered outputs. For all charts we compare the actual
solution sets after pulling back to the original group.
-/

namespace GI.Tables.Bounded

variable {G X : Type*} [Group G] [DecidableEq X] {ρ : RightAction G X} {x : X}
    {s R u v : List G} {m n c d : ℕ}

theorem search_order_unique (h : search ρ x s c m R = some u)
    (k : search ρ x s d n R = some v) : u = v := by
  induction m generalizing n R with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [search] at h k
      split at h
      · rename_i hs
        rw [ite_eq_left hs] at k
        exact Option.some.inj (h.symm.trans k)
      rename_i hs
      rw [ite_eq_right hs] at k
      split at h
      · split at k
        · exact ih h k
        contradiction
      contradiction

theorem representatives_order_unique
    (h : (representatives ρ x s c).isSome) (k : (representatives ρ x s d).isSome) :
    (representatives ρ x s c).get h = (representatives ρ x s d).get k :=
  search_order_unique (Option.some_get h).symm (Option.some_get k).symm

end GI.Tables.Bounded

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Quartic GI.Tables.Bounded

universe v

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,v} p P d} {x : Job M} (w : x.Seed) (i : w.Index)
    (aut : GI.Simple.ExceptionalAut.{0} d a) (hs : M.action.Simple)
    (hn : ¬ Principal M.action x.f)

theorem regular_directSolve (ht : w.order i ≤ cap d a) (v u : w.system.Component i) :
    (w.regularChart i hs hn).directSolve hs hn v u = w.regularSolve i aut hs hn ht v u := by
  let := w.componentEq i
  have h (r s : List (w.labels.stabilizer i)) (e : r = s)
      (hr : answers (Orbit.read (w.localAction i) v (w.localGens i) r u) =
        {g | (w.localAction i).act v g = u})
      (hs' : answers (Orbit.read (w.localAction i) v (w.localGens i) s u) =
        {g | (w.localAction i).act v g = u}) :
      (w.regularChart i hs hn).project v u _ hr =
        (w.regularChart i hs hn).project v u _ hs' := by
    subst s
    rfl
  apply h
  · exact representatives_order_unique _ _
  all_goals
    exact Orbit.read_exact _ _ _ _ _ (w.localGens_eq i)
      (representatives_valid (Option.some_get _).symm).2

theorem directService_regular (ht : w.order i ≤ cap d a) :
    w.directService i aut hs hn = w.service i aut hs hn := by
  rw [directService,service,dite_eq_left ht,dite_eq_left ht]
  have he := funext (fun v => funext (w.regular_directSolve i aut hs hn ht v))
  dsimp only
  rw [he]

theorem directService_total : (w.directService i aut hs hn).requestsTotal = 0 := by
  simp only [Service.requestsTotal,w.directService_requests,Finset.sum_const_zero]

theorem directService_semantics (E : Short.Engine) :
    let L := w.directService i aut hs hn
    let L' := w.service i aut hs hn
    answers (M.solve L.chart.action E L.allowed).1 =
      answers (M.solve L'.chart.action E L'.allowed).1 :=
  let L := w.directService i aut hs hn
  let L' := w.service i aut hs hn
  ((M.solve_exact L.chart.action E L.allowed).trans (L.exact hs)).trans
    ((M.solve_exact L'.chart.action E L'.allowed).trans (L'.exact hs)).symm

end GI.Vector.Affine.Job.Seed
