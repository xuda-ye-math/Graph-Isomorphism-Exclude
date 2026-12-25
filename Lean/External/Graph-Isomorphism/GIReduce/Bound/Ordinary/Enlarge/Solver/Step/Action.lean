module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Fragment

@[expose] public section

/-!
# A local action for one mixed task

Each action is supplied only its typed recursive callbacks. The
resulting program, its termination and global prices are obtained
without an induction hypothesis about any unrelated branch.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (r : B.Calls (fun z : R.Request C => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}


structure Action (work calls : ℕ) where
  body : R.ShortProgram C (B.Reply x)
  visits : R.ShortAnswers C → List (B.Child x)
  valid : ∀ f, ValidShort f body →
    (∀ q ∈ visits f, ValidShort f (r q) → B.Good (B.next x q) ((r q).run f)) →
    B.Good x (body.run f)
  localCost : ∀ f, body.localCost f ≤ work +
    ((visits f).map (fun q => (r q).localCost f)).sum
  requests : ∀ f, (body.requests f).length ≤ calls +
    ((visits f).map (fun q => ((r q).requests f).length)).sum
  balanced : ∀ f, B.Allowance x (visits f)

def Action.widen {work' calls' : ℕ} (h : Action r work calls) (hw : work ≤ work')
    (hn : calls ≤ calls') : Action r work' calls' where
  body := h.body
  visits := h.visits
  valid := h.valid
  localCost f := (h.localCost f).trans (Nat.add_le_add_right hw _)
  requests f := (h.requests f).trans (Nat.add_le_add_right hn _)
  balanced := h.balanced

abbrev Actions (R : Frame j) (C : Rules) (B : Branch.{n,i,0}) :=
  ∀ x (r : B.Calls (fun z : R.Request C => z.val.Reply) x),
    Action r (C.prices.work.eval (Scales.mk d).F j.measure)
      (C.prices.calls.eval (Scales.mk d).P j.measure)

namespace Actions

variable (S : Actions R C B)

def program : B.Program (fun z : R.Request C => z.val.Reply) where
  expand x g := (S x g).body
  visits x g := (S x g).visits

theorem correct : S.program.Correct (fun z y => z.val.Good y) :=
  fun x g => (S x g).valid

theorem balanced : S.program.Balanced :=
  fun x g => (S x g).balanced

theorem priced : S.program.Priced (C.prices.work.eval (Scales.mk d).F j.measure)
    (C.prices.calls.eval (Scales.mk d).P j.measure) :=
  ⟨fun x g => (S x g).localCost,fun x g => (S x g).requests⟩

def execution (root : B.Node) (hl : B.label root = R.taskLabel)
    (hm : B.mass root = R.taskMass) (he : B.Reply root = j.Reply)
    (hg : ∀ y, B.Good root y → j.Good (cast he y)) : R.Execution C where
  B := B
  root := root
  label := hl
  mass := hm
  result := he
  good := hg
  program := S.program

end Actions

end GI.Tasks.Branch
