module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Exit

@[expose] public section

/-!
# Reusing and charging typed callback fragments

Price increases only change the proof. A local fee is issued
before entering the existing query. Neither operation adds a
recursive visit.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {r : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}


namespace Fragment

variable (p : Fragment r α good guard mass eqns work calls)

def price {w c : ℕ} (hw : work ≤ w) (hc : calls ≤ c) :
    Fragment r α good guard mass eqns w c where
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

end GI.Tasks.Branch
