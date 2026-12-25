module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Matching
public import GIReduce.Abelian.Types.Ordinary.Quartic.PaidHistory

@[expose] public section

/-!
# Lifting the frame condition through a chart controller

The visited list is the concatenation of the visits to the requested
stages. A changed mass annotation preserves this list. For a saved
history that cannot arise, the controller inserts no calls.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.FiniteAlgebra.Transport

universe i

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d k : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} {x : Mixed.Ticket R k ⊕ X.Job}
    (go : (Mixed.family R k X).Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

local notation "B" => Mixed.family R k X

theorem pairedStageAction_clear (t : C.pairedHandlers r M q gate go m work calls)
    (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (hk : ((B).label x).kind = .preliminary) (hm : (B).mass x = m)
    (finish : r.Reply → (B).Reply x)
    (sound : ∀ a, (gate → r.Good q a ∧ Tables.Compact n a) → (B).Good x (finish a))
    (f : R.ShortAnswers c) (hp : ∀ s, Mixed.OrdinaryOnly X x ((t.piece s).visits f)) :
    Mixed.OrdinaryOnly X x ((C.pairedStageAction r M q gate go m work calls t spec hk hm finish sound).visits f) := by
  intro y hy
  obtain ⟨s,_,hsy⟩ := List.mem_flatMap.mp hy
  exact hp s y hsy

variable {C r M q gate go m work calls} {m' : ℕ}

def Preserves (a : C.pairedHandlers r M q gate go m work calls)
    (f : R.ShortAnswers c) : Prop :=
  ∀ s, Mixed.OrdinaryOnly X x ((a.piece s).visits f)

theorem rewriteMass_clear (eq : m = m') (a : C.pairedHandlers r M q gate go m work calls)
    (f : R.ShortAnswers c) (hp : ∀ s, Mixed.OrdinaryOnly X x ((a.piece s).visits f)) :
    Preserves (rewriteMass eq a) f := by
  subst m'
  exact hp

variable {P : Prop} (required : gate → P)
    (next : P → C.pairedHandlers r M q gate go m work calls)

theorem onHistory_clear (f : R.ShortAnswers c)
    (hp : ∀ h : P, Preserves (next h) f) :
    Preserves (onHistory required next) f := by
  by_cases h : P
  · erw [onHistory_eq required next h]
    exact hp h
  · unfold onHistory
    erw [dite_eq_right h]
    exact fun _ => Mixed.only_nil

end GI.Abelian.Preliminary.Cover.Chart
