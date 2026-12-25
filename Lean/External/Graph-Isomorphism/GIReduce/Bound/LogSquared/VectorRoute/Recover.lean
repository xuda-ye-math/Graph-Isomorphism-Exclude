module

public import GIReduce.Bound.LogSquared.VectorRoute.Table

@[expose] public section

/-!
# Returning to the original vector space after the restricted comparisons
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (C : N.Restriction) (B : Linear C.child R c w u work calls)
    (x : N.VectorPair) (f : Inputs R c w u)
    (hg : GammaHat d N.G) (hb : N.Bounds n)
    (A : Equations.Service (N := N) (N.available hg) R c w u (n^12) v t)

def recover (hs : N.action.Simple) (fee : ℕ) :
    Linear N R c w u (fee + (N.dimension^2*work + v)) (N.dimension^2*calls + t) where
  run y := .charge fee ((fill C B y).bind (finish C hg hb A))
  correct y f hf := by
    unfold Checks at hf
    rw [Query.requests,Query.requests_bind] at hf
    rw [Query.run,Query.run_bind]
    exact finish_good C y f hg hb A _ hs
      (fill_exact C B y f (fun z hz => hf z (List.mem_append_left _ hz)))
      (fun z hz => hf z (List.mem_append_right _ hz))
  price y f := by
    rw [Query.localCost,Query.requests,Query.localCost_bind,Query.requests_bind,List.length_append]
    have h₁ := fill_price C B y f hb
    have h₂ := finish_price C f hg hb A ((fill C B y).run f)
    exact ⟨Nat.add_le_add_left (Nat.add_le_add h₁.1 h₂.1) fee,Nat.add_le_add h₁.2 h₂.2⟩

def raise {a b : ℕ} (D : Linear N R c w u work calls) (ha : work ≤ a) (hb : calls ≤ b) :
    Linear N R c w u a b where
  run := D.run
  correct := D.correct
  price y f := ⟨(D.price y f).1.trans ha,(D.price y f).2.trans hb⟩


end GI.LogSquared.Wide.VectorRoute
end
