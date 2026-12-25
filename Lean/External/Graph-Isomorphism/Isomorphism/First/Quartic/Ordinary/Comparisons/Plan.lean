module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Call
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Replay
public import Isomorphism.First.Quartic.Ordinary.Regular.Debits

@[expose] public section

/-!
# Recording the real comparison and both ordinary exits

A plan stores the reply of the actual initial comparison and its two
ordered logs. The plan equations identify the result and both traces
with the branch fragment, and account for the local work of every
called exit by its occurrence in the underlying query.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

structure Plan (a : Site) where
  Value : Type
  Ticket : Type
  root : Bits
  state : Option Value → Bits
  final : Option Value → Bits
  first : Value → Ticket
  second : Value → Ticket
  exit : Ticket → Call a
  restore : ∀ i, (exit i).v.Reply → Option Value
  start : Option Value
  children : List (a.B.Child a.node)
  external : List (a.R.Request a.t.rules)
  cost : ℕ

namespace Plan

variable {a : Site} (p : Plan a)

def dialogue : Dialogue p.Value p.Ticket where
  root := p.root
  state := p.state
  final := p.final
  first := p.first
  second := p.second
  request i := (p.exit i).word.input
  response i := (p.exit i).word.reply ((p.exit i).branch.body.run a.f)
  restore i := p.restore i ((p.exit i).branch.body.run a.f)

def path := p.dialogue.path p.start
def answer := p.final (p.dialogue.result p.start)
def visits (i : p.Ticket) := (p.exit i).branch.visits a.f
def asks (i : p.Ticket) := (p.exit i).branch.body.requests a.f
def debit (i : p.Ticket) := (p.exit i).branch.body.localCost a.f

variable {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (z : Payload α) (g : Branch.Fragment a.go α ok guard mass eqns work calls)

structure Represents : Prop where
  input : z.input = p.root
  output : z.reply (g.body.run a.f) = p.answer
  trace : g.visits a.f = p.children ++ p.path.flatMap p.visits
  requests : g.body.requests a.f = p.external ++ p.path.flatMap p.asks
  amount : p.cost + (p.path.map p.debit).sum ≤ g.body.localCost a.f

def Covers : Prop := ∀ y ∈ p.children, (a.go y).localCost a.f ≤ p.cost

variable {p z g}

theorem Represents.le (e : p.Represents z g) : p.cost ≤ g.body.localCost a.f :=
  (Nat.le_add_right _ _).trans e.amount

theorem Represents.exit_le (e : p.Represents z g) {i : p.Ticket} (hi : i ∈ p.path) :
    (p.exit i).branch.body.localCost a.f ≤ g.body.localCost a.f :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := p.debit) hi)).trans
    ((Nat.le_add_left _ _).trans e.amount)

theorem Represents.covers (e : p.Represents z g) (h : p.Covers)
    (exit : ∀ i ∈ p.path, a.Covers (p.exit i).branch) : a.Covers g := by
  intro y hy
  rw [e.trace,List.mem_append] at hy
  rcases hy with hy | hy
  · exact (h y hy).trans e.le
  obtain ⟨i,hi,hiy⟩ := List.mem_flatMap.mp hy
  exact (exit i hi y hiy).trans (e.exit_le hi)

variable (p) (r : Engine) (k limit N : ℕ)

def Initial : Prop :=
  Run a.visible a.P a.f a.node k a.d r.compare p.root (p.state p.start)
    p.children p.external (space limit p.root.length) (r.bound N)

variable {p r k limit N} {c : Controller} {arm : Arm}

theorem Represents.performs (e : p.Represents z g) (b : Exit.Engine)
    (hN : 1 ≤ N) (hr : c.arm arm = r.routine k (b.routine k).code)
    (hb : (b.routine k).fee N ≤ r.bound N)
    (h : p.dialogue.Prepared p.start r k a.d N)
    (start : p.Initial r k (c.layers.fee N) N)
    (exit : ∀ i ∈ p.path, (p.exit i).Prepared b k N) :
    a.VisiblePerforms k c N arm z g := by
  unfold Site.VisiblePerforms
  rw [hr,e.input,e.output,e.trace,e.requests]
  exact p.dialogue.run p.start p.visits p.asks hN h start
    (fun i hi => ((p.exit i).run b hN (exit i hi) _).weaken le_rfl hb)

end Plan

end GI.Quartic.OrdinaryRAM.Regular.Comparison
