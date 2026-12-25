module

public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section

/-!
# Local actions for a fixed family of packets

The work and call budgets are independent parameters and the
source degree is part of the external question type.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (r : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

structure Action (work calls : ℕ) where
  body : Dialogue F c w u (B.Reply x)
  visits : Inputs F c w u → List (B.Child x)
  valid : ∀ f, Checks f body →
    (∀ q ∈ visits f, Checks f (r q) → B.Good (B.next x q) ((r q).run f)) →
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

abbrev Actions (F : Frame j) (c : Rules) (w u : ℕ) (B : Branch.{i,k,0}) (work calls : ℕ) :=
  ∀ x (r : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x), Action r work calls

namespace Actions

variable (S : Actions F c w u B work calls)

def program : B.Program (reply (F := F) (c := c) (w := w) (u := u)) where
  expand x g := (S x g).body
  visits x g := (S x g).visits

theorem correct : S.program.Correct valid := fun x g => (S x g).valid
theorem balanced : S.program.Balanced := fun x g => (S x g).balanced

theorem priced : S.program.Priced work calls :=
  ⟨fun x g => (S x g).localCost,fun x g => (S x g).requests⟩

def tree (root : B.Node) (hl : B.label root = F.taskLabel)
    (hm : B.mass root = F.taskMass) (he : B.Reply root = j.Reply)
    (hg : ∀ y, B.Good root y → j.Good (cast he y)) : Tree F c w u where
  B := B
  root := root
  label := hl
  mass := hm
  result := he
  good := hg
  program := S.program

end Actions
end GI.LogSquared.Wide
end
