module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Types.Ordinary.Quartic.History
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Trace

@[expose] public section

/-!
# Assembling the preliminary stages

Only a selected chart can emit the first test. The ordinary comparison
requires the right input to contain all relations. This holds for every
earlier reply as soon as the original request is full. The last stage
can solve any aligned pair, with no hypothesis on the earlier replies.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H Q I G : Type} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

variable (first : Test H)

abbrev FirstStep :=
  C.selected = true → Branch.Fragment go (Tables.Answer H) (C.gated q gate (.matching first))
    True 0 0 (work / 3) (calls / 3)

abbrev LastStep :=
  ∀ z, Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers z))
    True (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3)

def stageGuard : Stage H H H → Prop
  | .matching z => C.selected = true ∧ z = first
  | .ordinary z => gate → listGroup C.relations ≤ listGroup z.right.generators
  | .centers _ => True

def firstOnChart (step : C.FirstStep q gate go work calls first) (z : Test H) :
    Branch.Fragment go (Tables.Answer H) (C.gated q gate (.matching z))
      (C.stageGuard gate first (.matching z)) 0 0 (work / 3) (calls / 3) := by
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
  exact Branch.Fragment.terminal go (.done none)
    (fun _ hz => False.elim (h hz.1)) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

variable {K : I → Type} [∀ i, Group (K i)] {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (full : gate → r.Full q)
    (occurs : ∀ (f : ∀ s : Stage H H H, s.Reply) z, .matching z ∈ (C.transcript r M).requests f →
      C.selected = true ∧ z = first)

include h full occurs in
theorem stageGuard_holds (f : ∀ s : Stage H H H, s.Reply) :
    ∀ s ∈ (C.transcript r M).requests f, C.stageGuard gate first s := by
  intro s hs
  cases s with
  | matching z => exact occurs f z hs
  | ordinary z => exact fun hg => h.ordinary_full r M (full hg) C.computed f z hs
  | centers _ => exact True.intro

include h full occurs in
def assemble (start : C.FirstStep q gate go work calls first)
    (ordinary : ∀ z, Branch.Fragment go (Tables.Answer H) (C.gated q gate (.ordinary z))
      (C.stageGuard gate first (.ordinary z)) (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3))
    (last : C.LastStep q gate go m work calls) :
    C.pairedHandlers r M q gate go m work calls where
  guard := C.stageGuard gate first
  piece
    | .matching z => C.firstOnChart q gate go work calls first start z
    | .ordinary z => ordinary z
    | .centers z => last z
  inside _ := C.stageGuard_holds r M q gate first h full occurs _

end GI.Abelian.Preliminary.Cover.Chart
