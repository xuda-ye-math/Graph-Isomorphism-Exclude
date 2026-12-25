module

public import GIReduce.Bound.LogSquared.Stages.Ordinary
public import GIReduce.Abelian.Types.Ordinary.Quartic.Assemble
public import GIReduce.Abelian.Preliminary.Quartic.Match.First

@[expose] public section

/-!
# Guarded assembly with separate budgets for work and short requests
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H Q I G : Type} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d w l : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := c) (w := w) (u := l)) x)
    (m work calls : ℕ)

variable (first : Test H)

abbrev FirstStep :=
  C.selected = true → Wide.Fragment go (Tables.Answer H) (C.gated q gate (.matching first))
    True 0 0 work calls

abbrev LastStep :=
  ∀ z, Wide.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers z))
    True (GI.CFSG.Scale.ledger * m) 0 work calls

def firstOnChart (step : FirstStep C q gate go work calls first) (z : Test H) :
    Wide.Fragment go (Tables.Answer H) (C.gated q gate (.matching z))
      (C.stageGuard gate first (.matching z)) 0 0 work calls := by
  by_cases h : C.selected = true
  · let a := step h
    exact {
      body := a.body
      visits := a.visits
      valid := by
        intro f hz hf hr
        rw [hz.2]
        exact a.valid f True.intro hf hr
      localCost := fun f _ => a.localCost f True.intro
      requests := fun f _ => a.requests f True.intro
      fourth := fun f _ => a.fourth f True.intro }
  exact Wide.Fragment.terminal go (.done none)
    (fun _ hz => False.elim (h hz.1)) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

variable {K : I → Type} [∀ i, Group (K i)] {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (full : gate → r.Full q)
    (occurs : ∀ (f : ∀ s : Stage H H H, s.Reply) z, .matching z ∈ (C.transcript r M).requests f →
      C.selected = true ∧ z = first)

include h full occurs in
def assemble (start : FirstStep C q gate go work calls first)
    (ordinary : ∀ z, Wide.Fragment go (Tables.Answer H) (C.gated q gate (.ordinary z))
      (C.stageGuard gate first (.ordinary z)) (GI.CFSG.Scale.ledger * m) 0 work calls)
    (last : LastStep C q gate go m work calls) :
    handlers C r M q gate go m work calls where
  guard := C.stageGuard gate first
  piece
    | .matching z => firstOnChart C q gate go work calls first start z
    | .ordinary z => ordinary z
    | .centers z => last z
  inside _ := C.stageGuard_holds r M q gate first h full occurs _

end GI.LogSquared.Wide.Stages
end
