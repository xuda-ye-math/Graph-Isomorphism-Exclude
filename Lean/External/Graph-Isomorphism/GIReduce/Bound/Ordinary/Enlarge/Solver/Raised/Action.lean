module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Layers

@[expose] public section

/-!
# The raised-top ordinary action

This action composes all the remaining fragments with the concrete
two-stage query, including its full work and outside call counts.
A piece is charged only at an actual occurrence in the query.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Inflated

variable {b k : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {go}
    (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (D : ∀ q : F.Remaining ht hd k, Leg go work calls q)
    (f : R.ShortAnswers c)

def setupCost (u : Internal d) (b fee : ℕ) :=
  17*fee + (Elementary.Series.price b).eval (Scales.mk d).F u.measure +
    (Elementary.Series.price b).eval (Scales.mk d).F ((2*u.degree+2)^5)

theorem flat_bound {I J : Type*} (l : List I) (v : I → List J)
    (a : I → ℕ) (z : J → ℕ) {n m : ℕ} (hl : l.length ≤ m)
    (h : ∀ q ∈ l, a q ≤ n + ((v q).map z).sum) :
    (l.map a).sum ≤ m * n + ((l.flatMap v).map z).sum := by
  classical
  let g := fun q => if q ∈ l then a q else 0
  have he : l.map a = l.map g := List.map_congr_left fun q hq => (ite_eq_left hq).symm
  rw [he]
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right n hl) _)
  apply Route.price_flat
  intro q
  unfold g
  split
  · exact h q (by assumption)
  exact Nat.zero_le _

theorem price :
    (run A ha fee D).localCost f ≤ setupCost u b fee + (7+6*F.taskMass)*work +
      ((children A ha fee D f).map (fun z => (go z).localCost f)).sum := by
  rw [run,Query.localCost_substitute,Nat.add_assoc]
  exact Nat.add_le_add (F.layers_cost ht hd A ha fee (supplied D f))
    (flat_bound _ _ _ _ (F.layers_length ht hd A ha fee (supplied D f))
      (fun q hq => (D q).localCost f (inside A ha fee D f q hq)))

theorem count :
    ((run A ha fee D).requests f).length ≤ (7+6*F.taskMass)*calls +
      ((children A ha fee D f).map (fun z => ((go z).requests f).length)).sum := by
  rw [run,Query.requests_substitute,List.length_flatMap]
  exact flat_bound _ _ _ _ (F.layers_length ht hd A ha fee (supplied D f))
    (fun q hq => (D q).requests f (inside A ha fee D f q hq))

def action (hl : B.label x = F.taskLabel) (hm : B.mass x = F.taskMass)
    (he : u.Reply = B.Reply x) (hg : ∀ y, u.Good y → B.Good x (cast he y)) :
    Branch.Action go (setupCost u b fee + (7+6*F.taskMass)*work) ((7+6*F.taskMass)*calls) where
  body := (run A ha fee D).bind (fun y => .done (cast he y))
  visits := children A ha fee D
  valid f hf hr := by
    unfold ValidShort at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact hg _ (valid A ha fee D f hf hr)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact price A ha fee D f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact count A ha fee D f
  balanced f := balanced A ha fee D f hl hm

end Raised

end GI.Faithful.Ordinary.Frame
