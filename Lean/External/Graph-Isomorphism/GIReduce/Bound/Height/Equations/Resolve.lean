module

public import GIReduce.Bound.Height.Equations.Open

@[expose] public section

/-!
# A resolver for the pending jobs

A local computation may either close the request or forward exactly
one job. The resolver runs under the external service of the original
frame. Both cost bounds are stated in the measure of the current
frame and retain the exact callback cost as an additive term.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d k : ℕ} {i j : Internal d} {F : Frame j} {R : Frame i}
    {C : Rules} {ht : F.Exact} {hd : 5 ≤ d}

structure Resolution (u v : Monomial)
    (g : ∀ q : F.Open ht hd k, R.ShortProgram C q.Reply)
    (α : Type) (good : α → Prop) (guard : Prop) (mass eqns : ℕ) where
  body : R.ShortProgram C α
  visits : R.ShortAnswers C → List (F.Open ht hd k)
  valid : ∀ f, guard → ValidShort f body →
    (∀ q ∈ visits f, ValidShort f (g q) → q.Good ((g q).run f)) → good (body.run f)
  inside : ∀ f, guard → ∀ q ∈ visits f, q.Inside
  work : ∀ f, body.localCost f ≤ u.eval (Scales.mk d).F j.measure +
    ((visits f).map (fun q => (g q).localCost f)).sum
  calls : ∀ f, (body.requests f).length ≤ v.eval (Scales.mk d).P j.measure +
    ((visits f).map (fun q => ((g q).requests f).length)).sum
  charge : ∀ f, ((visits f).map Open.allowance).sum ≤ mass
  equations : ∀ f, ((visits f).map Open.equations).sum ≤ eqns
  length : ∀ f, (visits f).length ≤ 1

abbrev Resolve (u v : Monomial) (g : ∀ q : F.Open ht hd k, R.ShortProgram C q.Reply)
    (p : F.Pending ht hd k) :=
  Resolution u v g p.Reply p.Good p.Inside p.allowance p.equations

def Resolution.forward (u v : Monomial)
    (g : ∀ q : F.Open ht hd k, R.ShortProgram C q.Reply) (q : F.Open ht hd k) :
    Resolution u v g q.Reply q.Good q.Inside q.allowance q.equations where
  body := g q
  visits _ := [q]
  valid _ _ hf hr := hr q List.mem_cons_self hf
  inside _ hi _ hy := (List.mem_singleton.mp hy).symm ▸ hi
  work _ := Nat.le_add_left _ _
  calls _ := Nat.le_add_left _ _
  charge _ := le_rfl
  equations _ := le_rfl
  length _ := le_rfl

end GI.Faithful.Ordinary.Frame
