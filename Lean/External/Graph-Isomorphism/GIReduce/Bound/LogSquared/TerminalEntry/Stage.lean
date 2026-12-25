module

public import GIReduce.Bound.LogSquared.TerminalEntry.Principal

@[expose] public section

/-!
# Adaptive computations at the root with independent budgets
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

structure Stage (R : Frame j) (c : Rules) (l t : ℕ) {α : Type}
    (good : α → Prop) (work calls : ℕ) where
  body : Dialogue R c l t α
  valid : ∀ f, Checks f body → good (body.run f)
  priced : ∀ f, body.localCost f ≤ work ∧ (body.requests f).length ≤ calls

namespace Stage
variable {α β : Type} {good : α → Prop} {result : β → Prop} {a b : ℕ}
    (Q : Stage R c l t good work calls)

def done (x : α) (h : good x) : Stage R c l t good work calls :=
  ⟨.done x,fun _ _ => h,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩

def widen (hw : work ≤ a) (hc : calls ≤ b) : Stage R c l t good a b :=
  ⟨Q.body,Q.valid,fun f => ⟨(Q.priced f).1.trans hw,(Q.priced f).2.trans hc⟩⟩

def charge (z : ℕ) : Stage R c l t good (z+work) calls :=
  ⟨.charge z Q.body,Q.valid,fun f => ⟨Nat.add_le_add_left (Q.priced f).1 _,(Q.priced f).2⟩⟩

def map (g : α → β) (h : ∀ x, good x → result (g x)) : Stage R c l t result work calls where
  body := Q.body.bind fun x => .done (g x)
  valid f hf := by
    rw [Query.run_bind,Query.run]
    exact h _ (Q.valid f ((Series.check_bind f).mp hf).1)
  priced f := by
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,Query.requests,
      List.append_nil]
    exact Q.priced f

def bind (g : ∀ x, Stage R c l t (fun y => good x → result y) a b) :
    Stage R c l t result (work + a) (calls + b) where
  body := Q.body.bind fun x => (g x).body
  valid f hf := by
    rw [Query.run_bind]
    obtain ⟨hx,hy⟩ := (Series.check_bind f).mp hf
    exact (g _).valid f hy (Q.valid f hx)
  priced f := by
    rw [Query.localCost_bind,Query.requests_bind,List.length_append]
    have h := (g (Q.body.run f)).priced f
    exact ⟨Nat.add_le_add (Q.priced f).1 h.1,Nat.add_le_add (Q.priced f).2 h.2⟩

end Stage

end GI.LogSquared.Wide.TerminalEntry
end
