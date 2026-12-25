module

public import GIReduce.Bound.LogSquared.Wide.Continue

@[expose] public section


/-!
# Local prices and fourth-power accounting for the continuation

The overhead of each fragment counts once for every occurrence.
The fourth powers add before applying the common mass bound. Thus
three fragments, each of mass M, fit inside a budget of mass 2M.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Fragment

open GI.Tasks

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d width cap : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := C) (w := width) (u := cap)) x}
    {α β : Type} {I : Type*} {Ans : I → Type}
    {good : α → Prop} {valid : ∀ i, Ans i → Prop}
    {mass w c m r : ℕ}
    (P : Fragment go α good True mass 0 w c)
    (tail : α → Query Ans β)
    (L : ∀ i, Fragment go (Ans i) (valid i) True mass 0 m r)
    (f : Inputs R C width cap)

private theorem flat_mass {I J : Type*} (l : List I) (g : I → List J) (v : J → ℝ)
    {M : ℝ} (h : ∀ i, ((g i).map v).sum ≤ M) :
    ((l.flatMap g).map v).sum ≤ (l.length : ℝ)*M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_succ,
      add_mul,one_mul,add_comm _ M]
    exact add_le_add (h i) ih

theorem uniform_fourth :
    ((P.visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤ (mass:ℝ)^4 := by
  simpa only [Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero] using
    P.fourth f True.intro

theorem chain_fourth {k b : ℕ} (h : (P.chainLog tail L f).length ≤ k) (hb : k+1 ≤ b^4) :
    ((P.chainVisits tail L f).map (fun q => B.mass (B.next x q)^4)).sum ≤
      ((b*mass : ℕ):ℝ)^4 := by
  rw [chainVisits,List.map_append,List.sum_append,Nat.cast_mul,mul_pow]
  have hl := Nat.succ_le_succ h |>.trans hb
  have hv : ((P.chainLog tail L f).length : ℝ)+1 ≤ (b:ℝ)^4 := by exact_mod_cast hl
  apply le_trans (add_le_add (P.uniform_fourth f)
    (flat_mass _ _ _ (fun i => (L i).uniform_fourth f)))
  rw [add_comm,← add_one_mul]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

theorem chain_work {k n : ℕ} (h : (P.chainLog tail L f).length ≤ k)
    (ht : (tail (P.body.run f)).localCost (fun i => (L i).body.run f) ≤ n) :
    (P.continueWith tail L).localCost f ≤ w + n + k*m +
      ((P.chainVisits tail L f).map (fun q => (go q).localCost f)).sum := by
  rw [continueWith,Query.localCost_bind,Query.localCost_substitute,chainVisits,
    List.map_append,List.sum_append]
  apply (Nat.add_le_add (P.localCost f True.intro) (Nat.add_le_add ht
    ((Route.price_flat (P.chainLog tail L f) _ _ _
      (fun i => (L i).localCost f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)))).trans
  omega

theorem chain_calls {k : ℕ} (h : (P.chainLog tail L f).length ≤ k) :
    ((P.continueWith tail L).requests f).length ≤ c + k*r +
      ((P.chainVisits tail L f).map (fun q => ((go q).requests f).length)).sum := by
  rw [P.continueWith_requests,List.length_append,Route.length_sum,chainVisits,
    List.map_append,List.sum_append]
  apply (Nat.add_le_add (P.requests f True.intro)
    ((Route.price_flat (P.chainLog tail L f) _ _ _
      (fun i => (L i).requests f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))).trans
  omega

def chain {k b n : ℕ} {done : β → Prop}
    (he : ∀ a, good a → ∀ g, (∀ i ∈ (tail a).requests g, valid i (g i)) → done ((tail a).run g))
    (ht : ∀ a g, (tail a).localCost g ≤ n ∧ ((tail a).requests g).length ≤ k)
    (hb : k+1 ≤ b^4) :
    Fragment go β done True (b*mass) 0 (w+n+k*m) (c+k*r) where
  body := P.continueWith tail L
  visits := P.chainVisits tail L
  valid f _ := P.continueWith_correct tail L f he
  localCost f _ := P.chain_work tail L f (ht _ _).2 (ht _ _).1
  requests f _ := P.chain_calls tail L f (ht _ _).2
  fourth f _ := le_add_of_le_of_nonneg
    (P.chain_fourth tail L f (ht _ _).2 hb) (by positivity)

end GI.LogSquared.Wide.Fragment
end
