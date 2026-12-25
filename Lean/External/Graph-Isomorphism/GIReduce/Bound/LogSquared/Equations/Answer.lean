module

public import GIReduce.Bound.LogSquared.Equations.Perfect

@[expose] public section

/-!
# Uniform reply and cost guarantees for the projected equation
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M v t : ℕ} [Fact p.Prime]
    {N : GI.Vector.Affine.Frame.{0,0} p (Fin s) d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)
    (B : Linear N R c w u work calls) (f : Inputs R c w u)
    (A : Service T R c w u M v t) (fee : ℕ)

structure Solution (x : GI.Vector.Affine.Job N) (R : Frame j) (c : Rules)
    (w u work calls : ℕ) where
  run : Dialogue R c w u N.Raw
  correct : ∀ f, Checks f run → x.Good (run.run f)
  priced : ∀ f, run.localCost f ≤ work ∧ (run.requests f).length ≤ calls

namespace Solution

def price {a b : ℕ} (Q : Solution x R c w u work calls) (hw : work ≤ a) (hc : calls ≤ b) :
    Solution x R c w u a b where
  run := Q.run
  correct := Q.correct
  priced f := ⟨(Q.priced f).1.trans hw,(Q.priced f).2.trans hc⟩

def charge (Q : Solution x R c w u work calls) (n : ℕ) :
    Solution x R c w u (n+work) calls where
  run := .charge n Q.run
  correct := Q.correct
  priced f := ⟨Nat.add_le_add_left (Q.priced f).1 n,(Q.priced f).2⟩

def done (z : x.Reply) : Solution x R c w u work calls where
  run := .done z.answer
  correct _ _ := ⟨z.correct,z.short⟩
  priced _ := ⟨Nat.zero_le _,Nat.zero_le _⟩

def translate (a : N.V) (ha : x.origin = some a) : Solution x R c w u work calls where
  run := (B.compare a (x.target+a)).bind fun z => .done z.data
  correct f hf := by
    unfold Checks at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact ⟨(B.exact a (x.target+a) f hf).trans (x.linear_fiber ha).symm,
      ((B.compare _ _).run f).short⟩
  priced f := by
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    exact B.priced _ _ f

def fromRows (hs : N.action.Simple) (h : Room s l M T.gens.length) :
    Solution x R c w u (l^2*work + (fee+v)) (l^2*calls+t) where
  run := perfect D T B A fee h
  correct f := perfect_good D T B f A fee h hs
  priced f := perfect_price D T B f A fee h

end Solution


end GI.LogSquared.Wide.Equations
end
