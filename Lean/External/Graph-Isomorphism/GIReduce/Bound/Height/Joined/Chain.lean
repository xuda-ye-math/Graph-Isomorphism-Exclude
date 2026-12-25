module

public import GIReduce.Bound.Height.Joined.Price

@[expose] public section

/-!
# Composition of one initial fragment and bounded follow-ups

Only the correctness hypothesis about the follow-ups can use the
correctness of the first answer. The price and mass bounds cover
all answers, including answers that fail their own specifications.
-/

noncomputable section

namespace GI.Tasks.Branch.Fragment

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {α β : Type} {I : Type*} {Ans : I → Type}
    {good : α → Prop} {valid : ∀ i, Ans i → Prop}
    {mass w c m r : ℕ}
    (P : Fragment go α good True mass 0 w c)
    (tail : α → Query Ans β)
    (L : ∀ i, Fragment go (Ans i) (valid i) True mass 0 m r)
    (f : R.ShortAnswers C)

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

end GI.Tasks.Branch.Fragment
