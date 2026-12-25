module

public import GIReduce.Bound.LogSquared.Wide.Action
public import GIReduce.Bound.LogSquared.Layers.Interval
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Action

@[expose] public section

/-!
# Combining all raw structural tasks into a single action

A single callback is used per visited occurrence. The structural
cost includes the affine selectors in both copies of the frame.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (go : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Pieces
variable {v : Internal d} {R : Frame v} {ht : R.Exact} {hd : 5 ≤ d}

abbrev Leg (work calls : ℕ) (q : R.RawRemaining ht hd) :=
  Fragment go q.Reply q.Good q.Inside q.allowance q.equations work calls

variable {go} (fee : ℕ) (D : ∀ q : R.RawRemaining ht hd, Leg go work calls q)
    (f : Inputs F c w u)

def run : Dialogue F c w u v.Reply :=
  (R.rawLayers ht hd fee).substitute (fun q => (D q).body)

def supplied : R.RawServices ht hd := fun q => (D q).body.run f

def asked := (R.rawLayers ht hd fee).requests (supplied D f)

def children := (asked fee D f).flatMap (fun q => (D q).visits f)

theorem inside (q : R.RawRemaining ht hd) (hq : q ∈ asked fee D f) : q.Inside :=
  R.rawLayers_inside ht hd fee (supplied D f) q hq

theorem valid (hf : Checks f (run fee D))
    (hr : ∀ z ∈ children fee D f,
      Checks f (go z) → B.Good (B.next x z) ((go z).run f)) :
    v.Good ((run fee D).run f) := by
  unfold Checks at hf
  rw [run,Query.requests_substitute] at hf
  rw [run,Query.run_substitute]
  apply R.rawLayers_good
  intro q hq
  exact (D q).valid f (inside fee D f q hq)
    (fun y hy => hf y (List.mem_flatMap.mpr ⟨q,hq,hy⟩))
    (fun z hz => hr z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))

theorem balanced (hl : B.label x = R.taskLabel) (hm : B.mass x = R.taskMass) :
    B.Allowance x (children fee D f) := by
  apply Branch.grouped _ RawRemaining.allowance RawRemaining.equations B x (fun q => (D q).visits f)
  · rw [hl]
    intro he
    cases he
  · exact fun q hq => (D q).fourth f (inside fee D f q hq)
  · rw [hm]
    apply (Nat.cast_le.mpr (R.rawLayers_allowance ht hd fee (supplied D f))).trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((by decide : 2^18 ≤ 2^48).trans GI.CFSG.Scale.ledger_ge))
      (Nat.cast_nonneg _)
  rw [hm]
  apply (Nat.cast_le.mpr (R.rawLayers_equations ht hd fee (supplied D f))).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

def setupCost (v : Internal d) (fee : ℕ) :=
  17*fee + Affine.Raw.price d v.measure + Affine.Raw.price d ((2*v.degree+2)^5)

theorem price :
    (run fee D).localCost f ≤ setupCost v fee + (7+6*R.taskMass)*work +
      ((children fee D f).map (fun z => (go z).localCost f)).sum := by
  rw [run,Query.localCost_substitute,Nat.add_assoc]
  exact Nat.add_le_add (R.rawLayers_cost ht hd fee (supplied D f))
    (Raised.flat_bound _ _ _ _ (R.rawLayers_length ht hd fee (supplied D f))
      (fun q hq => (D q).localCost f (inside fee D f q hq)))

theorem count :
    ((run fee D).requests f).length ≤ (7+6*R.taskMass)*calls +
      ((children fee D f).map (fun z => ((go z).requests f).length)).sum := by
  rw [run,Query.requests_substitute,List.length_flatMap]
  exact Raised.flat_bound _ _ _ _ (R.rawLayers_length ht hd fee (supplied D f))
    (fun q hq => (D q).requests f (inside fee D f q hq))

def action (hl : B.label x = R.taskLabel) (hm : B.mass x = R.taskMass)
    (he : v.Reply = B.Reply x) (hg : ∀ y, v.Good y → B.Good x (cast he y)) :
    Action go (setupCost v fee + (7+6*R.taskMass)*work) ((7+6*R.taskMass)*calls) where
  body := (run fee D).bind (fun y => .done (cast he y))
  visits := children fee D
  valid f hf hr := by
    unfold Checks at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact hg _ (valid fee D f hf hr)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact price fee D f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact count fee D f
  balanced f := balanced fee D f hl hm

end Pieces
end GI.LogSquared.Wide
end
