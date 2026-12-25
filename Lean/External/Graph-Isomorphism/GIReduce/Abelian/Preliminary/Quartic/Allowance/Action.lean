module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Ledger
public import GIReduce.Abelian.Preliminary.Controller.Compile

@[expose] public section

/-!
# Preliminary scripts with an ordinary comparison on paired points

The original substitution rule applies without changing any program,
reply or visit. The balance proof uses the actual fourth powers of the
two ordinary stages rather than the bound for an equation service.
-/

noncomputable section

namespace GI.Abelian.Preliminary

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    {H P U α : Type} (p : Query (@Stage.Reply H P U) α)
    (good : ∀ s : Stage H P U, s.Reply → Prop)
    (a work calls : ℕ)

structure PairedController where
  guard : Stage H P U → Prop
  piece : ∀ s : Stage H P U, Branch.Fragment go s.Reply (good s) (guard s)
    (s.pairedCharge a) 0 work calls
  inside : ∀ f : R.ShortAnswers C, ∀ s ∈ p.requests
    (Query.induced (fun i => (piece i).body) f), guard s

namespace PairedController

variable {go p good a work calls} (t : PairedController go p good a work calls)
    (f : R.ShortAnswers C)

def service := Query.induced (fun s => (t.piece s).body) f

def body : R.ShortProgram C α := p.substitute fun s => (t.piece s).body

def visits := (p.requests (t.service f)).flatMap (fun s => (t.piece s).visits f)

/-- Only the older substitution proof uses this relaxed ledger.
The bound on recursive mass below uses the original fragments. -/
private def relax : Controller go p good a a work calls where
  guard := t.guard
  piece s :=
    { body := (t.piece s).body
      visits := (t.piece s).visits
      valid := (t.piece s).valid
      localCost := (t.piece s).localCost
      requests := (t.piece s).requests
      fourth := by
        intro g h
        apply ((t.piece s).fourth g h).trans
        cases s <;> simp [Stage.pairedCharge, Stage.ordinaryCharge, Stage.equationCharge]
        exact le_mul_of_one_le_left (by positivity) (by norm_num) }
  inside := t.inside

theorem valid (hf : ValidShort f t.body)
    (hr : ∀ y ∈ t.visits f, ValidShort f (go y) → B.Good (B.next x y) ((go y).run f)) :
    ∀ s ∈ p.requests (t.service f), good s (t.service f s) :=
  t.relax.valid f hf hr

theorem work_bound (s : Stage.Schedule (p.requests (t.service f))) :
    t.body.localCost f ≤ p.localCost (t.service f) + 3*work +
      ((t.visits f).map (fun y => (go y).localCost f)).sum :=
  t.relax.work_bound f s

theorem calls_bound (s : Stage.Schedule (p.requests (t.service f))) :
    (t.body.requests f).length ≤ 3*calls +
      ((t.visits f).map (fun y => ((go y).requests f).length)).sum :=
  t.relax.calls_bound f s

variable (hk : (B.label x).kind = .preliminary) (ha : (a : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x)

include ha in
theorem fourth (s : Stage.Schedule (p.requests (t.service f))) :
    ((t.visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤ 2^GI.CFSG.Scale.branchBits * B.mass x^4 := by
  apply s.paired_fourth (fun i => (t.piece i).visits f) _ _ ha
  exact fun i hi => by simpa using (t.piece i).fourth f (t.inside f i hi)

include hk ha

theorem balanced (s : Stage.Schedule (p.requests (t.service f))) :
    B.Allowance x (t.visits f) := by
  rw [Branch.Allowance, hk, ite_eq_right (by decide)]
  exact t.fourth f ha s

def action {base : ℕ} (finish : α → B.Reply x)
    (hs : ∀ g, Stage.Schedule (p.requests g))
    (hc : ∀ g, p.localCost g ≤ base)
    (sound : ∀ g, (∀ s ∈ p.requests g, good s (g s)) → B.Good x (finish (p.run g))) :
    Branch.Action go (base + 3*work) (3*calls) where
  body := t.body.bind (fun y => .done (finish y))
  visits := t.visits
  valid g hf hr := by
    unfold ValidShort at hf
    simp only [Query.requests_bind, Query.requests, List.append_nil] at hf
    rw [Query.run_bind, Query.run, body, Query.run_substitute]
    exact sound _ (t.valid g hf hr)
  localCost g := by
    rw [Query.localCost_bind, Query.localCost, add_zero]
    exact (t.work_bound g (hs _)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (hc _) _) _)
  requests g := by
    rw [Query.requests_bind, Query.requests, List.append_nil]
    exact t.calls_bound g (hs _)
  balanced g := t.balanced g hk ha (hs _)

end PairedController

end GI.Abelian.Preliminary
