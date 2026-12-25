module

public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section

/-!
# Embedding fragments into a common budget

Guard strengthening and larger allowances leave the visited children
and all replies unchanged.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    {r : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x}
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Fragment

variable (p : Fragment r α good guard mass eqns work calls)

def price {work' calls' : ℕ} (hw : work ≤ work') (hc : calls ≤ calls') :
    Fragment r α good guard mass eqns work' calls' where
  body := p.body
  visits := p.visits
  valid := p.valid
  localCost f hg := (p.localCost f hg).trans (Nat.add_le_add_right hw _)
  requests f hg := (p.requests f hg).trans (Nat.add_le_add_right hc _)
  fourth := p.fourth

def charge (fee : ℕ) : Fragment r α good guard mass eqns (fee + work) calls where
  body := .charge fee p.body
  visits := p.visits
  valid := p.valid
  localCost f hg := by
    rw [Query.localCost,Nat.add_assoc]
    exact Nat.add_le_add_left (p.localCost f hg) _
  requests := p.requests
  fourth := p.fourth

def adapt {mass' eqns' : ℕ} {guard' : Prop}
    (hg : guard' → guard) (hm : mass ≤ mass') (he : eqns ≤ eqns') :
    Fragment r α good guard' mass' eqns' work calls where
  body := p.body
  visits := p.visits
  valid f h := p.valid f (hg h)
  localCost f h := p.localCost f (hg h)
  requests f h := p.requests f (hg h)
  fourth f h := (p.fourth f (hg h)).trans (add_le_add
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr he) _) (by norm_num)))

end Fragment

end GI.LogSquared.Wide
end
