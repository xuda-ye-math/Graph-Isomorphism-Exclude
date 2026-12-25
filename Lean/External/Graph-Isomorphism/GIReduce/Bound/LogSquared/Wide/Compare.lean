module

public import GIReduce.Bound.LogSquared.Wide.Fragment
public import GIReduce.Bound.Ordinary.Enlarge.Solve

@[expose] public section

/-!
# Recovering the exact intersection from a comparison of enlarged groups

The enlarged comparison uses the root packet family. Each restoration
has a separate callback. This applies to either choice of row alphabet.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Linked
variable {B : Branch.{i,k,0}} {x : B.Node}
    (go : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

variable {G Q : Type} [Group G] [Group Q] {l s r n : ℕ} {Y : Presented d l s r n G Q}
    (A D : Y.Side) (t : Perm n) {p h : ℕ}

structure Comparison (F : Frame j) (c : Rules) (w u p h : ℕ) where
  body : Dialogue F c w u (Answer (A.Pairs D))
  valid : ∀ f, Checks f body → values (body.run f) = A.agreement D t
  work : ∀ f, body.localCost f ≤ p
  calls : ∀ f, (body.requests f).length ≤ h

abbrev Restore (work calls : ℕ) (q : A.Ticket D) :=
  Fragment go q.Reply q.job.Good True q.frame.taskMass 0 work calls

namespace Comparison

variable {A D t go} (P : Comparison A D t F c w u p h)
    (L : ∀ q : A.Ticket D, Restore go A D work calls q)
    (fee : ℕ) (f : Inputs F c w u)

def program : Dialogue F c w u (Answer (G × G)) :=
  .charge fee (P.body.bind fun z =>
    ((A.restore D fee z).substitute (fun q => (L q).body)).bind fun out =>
      .charge fee (.done (A.recover D out)))

def attempt := A.restore D fee (P.body.run f)

def log := (P.attempt fee f).requests (fun q => (L q).body.run f)

def visits := (P.log L fee f).flatMap (fun q => (L q).visits f)

theorem run : (P.program L fee).run f =
    A.recover D ((P.attempt fee f).run (fun q => (L q).body.run f)) := by
  simp only [program,Query.run,Query.run_bind,Query.run_substitute]
  rfl

theorem requests : (P.program L fee).requests f =
    P.body.requests f ++ (P.log L fee f).flatMap (fun q => (L q).body.requests f) := by
  simp only [program,Query.requests,Query.requests_bind,Query.requests_substitute,List.append_nil]
  rfl

theorem length : (P.log L fee f).length ≤ 2 :=
  (A.restore_price D _ _ _).2

theorem correct (hf : Checks f (P.program L fee))
    (hr : ∀ z ∈ P.visits L fee f, Checks f (go z) → B.Good (B.next x z) ((go z).run f)) :
    values ((P.program L fee).run f) = A.target D t := by
  unfold Checks at hf
  rw [P.requests] at hf
  have he := P.valid f (fun z hz => hf z (List.mem_append_left _ hz))
  rw [P.run,attempt]
  apply A.recover_exact D t
  rw [A.restore_exact D _ _ _ (fun q hq =>
    (L q).valid f True.intro
      (fun z hz => hf z (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,hz⟩)))
      (fun z hz => hr z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))),he]
  rfl

end Comparison
end GI.LogSquared.Wide
end
