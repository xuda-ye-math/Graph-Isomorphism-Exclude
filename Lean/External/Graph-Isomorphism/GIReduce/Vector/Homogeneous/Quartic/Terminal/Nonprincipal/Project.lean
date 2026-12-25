module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Orbit

@[expose] public section

/-!
# Direct fibers in the original narrow chart

When a later diagonal call needs permutation coordinates, keep the
chart selected by the existing service. Compute the transporter by a
single bounded local orbit and project its compressed answer to that
chart. Neither its width nor its listing budget increases. The local
search makes no position requests.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Quartic GI.Tables.Bounded

universe v

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,v} p P d} {x : Job M} {w : x.Seed} {i : w.Index}

namespace Chart

variable (C : w.Chart i) (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

def directSolve (v u : w.system.Component i) : C.Reply v u := by
  letI := w.componentEq i
  let R := representatives (w.localAction i) v (w.localGens i) (workScale d)
  have hr : R.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro h
    exact (Orbit.overflow _ _ _ h).not_ge
      ((w.local_bound i hs hn).trans (w.embeds_image i).aut_work)
  exact C.project v u (Orbit.read (w.localAction i) v (w.localGens i) (R.get hr) u)
    (Orbit.read_exact _ _ _ _ _ (w.localGens_eq i)
      (representatives_valid (Option.some_get hr).symm).2)

end Chart

variable (w i) (aut : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

def directService : Service a w i :=
  if ht : w.order i ≤ cap d a then
    let C := w.regularChart i hs hn
    ⟨C,ht,0,Nat.zero_le _,C.directSolve hs hn,fun _ _ => 0,fun _ _ => Nat.zero_le _⟩
  else
    let t := w.recognize i (w.large_order i aut (Nat.lt_of_not_ge ht))
    have hd : d ≤ cap d a := ((Nat.le_add_right _ 2).trans (Scales.mk d).degree_le_P).trans
      (Nat.le_self_pow (by omega) _)
    let C := t.chart hs hn
    ⟨C,t.bounded.trans hd,t.count,t.short,C.directSolve hs hn,
      fun _ _ => 0,fun _ _ => Nat.zero_le _⟩

theorem directService_chart :
    (w.directService i aut hs hn).chart = (w.service i aut hs hn).chart := by
  unfold directService service
  split <;> rfl

theorem directService_listed :
    (w.directService i aut hs hn).listed = (w.service i aut hs hn).listed := by
  unfold directService service
  split <;> rfl

theorem directService_requests (v u : w.system.Component i) :
    (w.directService i aut hs hn).requests v u = 0 := by
  unfold directService
  split <;> rfl

theorem directService_run (v u : w.system.Component i) :
    (w.directService i aut hs hn).run v u =
      (w.directService i aut hs hn).chart.directSolve hs hn v u := by
  let P (L : Service a w i) := L.run v u = L.chart.directSolve hs hn v u
  change P (w.directService i aut hs hn)
  unfold directService
  split <;> rfl

end GI.Vector.Affine.Job.Seed
