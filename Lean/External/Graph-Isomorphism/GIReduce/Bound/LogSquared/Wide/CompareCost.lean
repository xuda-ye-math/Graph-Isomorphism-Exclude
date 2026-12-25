module

public import GIReduce.Bound.LogSquared.Wide.Compare
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Ledger

@[expose] public section

/-!
# Additive accounting for both restorations

At most two tickets are reached, even on arbitrary answers.
The recursive terms remain separate from the comparison.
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

variable {G Q : Type} [Group G] [Group Q] {l s r n : ℕ} {Y : Presented d l s r n G Q}
    (A D : Y.Side) (t : Perm n) {p h : ℕ}

namespace Comparison

variable {A D t go} (P : Comparison A D t F c w u p h)
    (L : ∀ q : A.Ticket D, Restore go A D work calls q)
    (fee : ℕ) (f : Inputs F c w u)

theorem local_cost :
    (P.program L fee).localCost f ≤ 4*fee + P.body.localCost f +
      ((P.log L fee f).map (fun q => (L q).body.localCost f)).sum := by
  simp only [program,Query.localCost,Query.localCost_bind,Query.localCost_substitute,Nat.add_zero]
  have h := (A.restore_price D fee (P.body.run f)
    (fun q => (L q).body.run f)).1
  change (P.attempt fee f).localCost (fun q => (L q).body.run f) ≤ _ at h
  change fee + (P.body.localCost f + (((P.attempt fee f).localCost
    (fun q => (L q).body.run f) + ((P.log L fee f).map
      (fun q => (L q).body.localCost f)).sum) + fee)) ≤ _
  omega

theorem program_work :
    (P.program L fee).localCost f ≤ 4*fee + p + 2*work +
      ((P.visits L fee f).map (fun z => (go z).localCost f)).sum := by
  apply (P.local_cost L fee f).trans
  rw [Nat.add_assoc _ (2*work)]
  exact Nat.add_le_add (Nat.add_le_add_left (P.work f) _)
    ((Route.price_flat _ _ _ _ (fun q => (L q).localCost f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.length L fee f)) _))

theorem program_calls :
    ((P.program L fee).requests f).length ≤ h + 2*calls +
      ((P.visits L fee f).map (fun z => ((go z).requests f).length)).sum := by
  rw [P.requests,List.length_append,List.length_flatMap,Nat.add_assoc h]
  exact Nat.add_le_add (P.calls f)
    ((Route.price_flat _ _ _ _ (fun q => (L q).requests f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.length L fee f)) _))

theorem program_fourth (bound : ∀ q : A.Ticket D, q.frame.taskMass ≤ mass) :
    ((P.visits L fee f).map (fun z => B.mass (B.next x z)^4)).sum ≤
      ((2*mass:ℕ):ℝ)^4 := by
  apply le_trans (Branch.ordinary_flat (P.log L fee f) _ (fun q => q.frame.taskMass)
    _ (fun q => ?_))
  · apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr ((Query.map_sum_le _ _ mass (fun q _ => bound q)).trans
      (Nat.mul_le_mul_right _ (P.length L fee f)))
  simpa only [Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero] using
    (L q).fourth f True.intro

def fragment (bound : ∀ q : A.Ticket D, q.frame.taskMass ≤ mass) :
    Fragment go (Answer (G × G)) (fun y => values y = A.target D t) True (2*mass) 0
      (4*fee + p + 2*work) (h + 2*calls) where
  body := P.program L fee
  visits := P.visits L fee
  valid f _ := P.correct L fee f
  localCost f _ := P.program_work L fee f
  requests f _ := P.program_calls L fee f
  fourth f _ := le_add_of_le_of_nonneg (P.program_fourth L fee f bound) (by positivity)

end Comparison
end GI.LogSquared.Wide
end
