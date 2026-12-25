module

public import GIReduce.Abelian.Types.Ordinary.Quartic.PaidController
public import GIReduce.Abelian.Types.Ordinary.Quartic.History

@[expose] public section

/-!
# Changing the formula for the preliminary mass

A change by propositional equality does not insert new visits. The
extension at an impossible history does not insert any visits either.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

variable {C r M q gate go m work calls} {m' : ℕ}

def rewriteMass (eq : m = m') (a : C.pairedHandlers r M q gate go m work calls) :
    C.pairedHandlers r M q gate go m' work calls := by
  rw [← eq]
  exact a

theorem rewriteMass_pays (eq : m = m') (a : C.pairedHandlers r M q gate go m work calls)
    (f : R.ShortAnswers c) (hp : ∀ s, (a.piece s).Pays f) :
    ∀ s, ((rewriteMass eq a).piece s).Pays f := by
  subst m'
  exact hp

variable {P : Prop}
    (required : gate → P)
    (next : P → C.pairedHandlers r M q gate go m work calls)

theorem onHistory_pays (f : R.ShortAnswers c)
    (hp : ∀ (h : P) s, ((next h).piece s).Pays f) :
    ∀ s, ((onHistory required next).piece s).Pays f := by
  by_cases h : P
  · rw [onHistory_eq _ _ h]
    exact hp h
  · rw [onHistory,dite_eq_right h]
    exact fun _ _ hy => (List.not_mem_nil hy).elim

end GI.Abelian.Preliminary.Cover.Chart
