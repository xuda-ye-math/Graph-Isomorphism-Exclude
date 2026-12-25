module

public import GIReduce.Bound.Ordinary.Nonprincipal.Trace
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Fragment

@[expose] public section

/-!
# Typed recursive addresses for the preliminary questions

A short question is promoted through the given bridge. A bounded
preliminary question uses one child at its actual address. An
oversized question can be rejected without a call. The application
will prove that this last case is absent on every trace.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Tasks GI.Abelian.Preliminary GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary.Task

universe n i

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    {B : Branch.{n,i,0}} {x : B.Node} {G : Type}

structure Routes (B : Branch.{n,i,0}) (x : B.Node) (G : Type) where
  mass : ℕ
  fits : GI.Abelian.Preliminary.Request G → Prop
  test : DecidablePred fits
  good : ∀ y : GI.Abelian.Preliminary.Request G, y.Reply → Prop
  port : ∀ y, fits y → B.Port x y.Reply (good y) mass

namespace Routes

attribute [local instance] test

variable (D : Routes B x G) (L : R.Bridge F C c)
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    (f : R.ShortAnswers C)

def send : (t : OrbitTicket F c G) → R.ShortProgram C t.Reply
  | .ordinary z => .ask (L.up z) .done
  | .preliminary y =>
    if hy : D.fits y then
      let p := D.port y hy
      (go p.child).bind fun a => .done (cast p.result a)
    else .done none

def visits : OrbitTicket F c G → List (B.Child x)
  | .ordinary _ => []
  | .preliminary y => if hy : D.fits y then [(D.port y hy).child] else []

def allowed : OrbitTicket F c G → Prop
  | .ordinary _ => True
  | .preliminary y => D.fits y

def valid : (t : OrbitTicket F c G) → t.Reply → Prop
  | .ordinary z => z.val.Good
  | .preliminary y => D.good y

theorem send_valid (t : OrbitTicket F c G) (ht : D.allowed t)
    (hf : ValidShort f (D.send L go t))
    (hr : ∀ z ∈ D.visits t, ValidShort f (go z) → B.Good (B.next x z) ((go z).run f)) :
    D.valid t ((D.send L go t).run f) := by
  cases t with
  | ordinary z => exact hf (L.up z) List.mem_cons_self
  | preliminary y =>
    change D.fits y at ht
    rw [visits,dite_eq_left ht] at hr
    rw [send,dite_eq_left ht,Query.run_bind,Query.run]
    unfold ValidShort at hf
    rw [send,dite_eq_left ht,Query.requests_bind,Query.requests,List.append_nil] at hf
    exact (D.port y ht).sound _ (hr _ List.mem_cons_self hf)

theorem send_cost (t : OrbitTicket F c G) :
    (D.send L go t).localCost f =
      ((D.visits t).map fun z => (go z).localCost f).sum := by
  cases t with
  | ordinary => rfl
  | preliminary y =>
    by_cases hy : D.fits y <;>
      simp only [send,visits,hy,↓reduceDIte,Query.localCost_bind,Query.localCost,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]

theorem send_length (t : OrbitTicket F c G) :
    ((D.send L go t).requests f).length ≤ 1 +
      ((D.visits t).map fun z => ((go z).requests f).length).sum := by
  cases t with
  | ordinary => exact le_rfl
  | preliminary y =>
    by_cases hy : D.fits y <;> simp [send,visits,hy,Query.requests]

theorem visit_mass (t : OrbitTicket F c G) :
    ((D.visits t).map fun z => B.mass (B.next x z)^4).sum ≤
      ((OrbitTicket.selected t).toList.length : ℝ) * (D.mass : ℝ)^4 := by
  cases t with
  | ordinary => simp [visits,OrbitTicket.selected]
  | preliminary y =>
    simp only [visits,OrbitTicket.selected,Option.toList_some,List.length_singleton,Nat.cast_one,one_mul]
    split
    · rename_i hy
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact pow_le_pow_left₀ (zero_le_one.trans (B.positive _)) (D.port y hy).small _
    simp

end Routes
end GI.Faithful.Ordinary.OrbitSolver
