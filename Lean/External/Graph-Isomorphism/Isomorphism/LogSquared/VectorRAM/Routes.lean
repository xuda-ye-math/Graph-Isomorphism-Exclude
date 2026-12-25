module

public import Isomorphism.LogSquared.BlockRAM.Packet

@[expose] public section

/-! # The three possible outcomes of a relative-action test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

abbrev Test (e : ℕ) := ∀ (h : Host e) (v : VectorEntry.Child h.x.F e),
  Core.Result (pairQuery v) → Script → Bits → Prop

structure Leaf (h : Host e) where
  v : VectorEntry.Child h.x.F e
  ordered : v.frame.points.Nodup
  core : Core.Result (pairQuery v)
  chosen : v.problem.findCore = .inl core

namespace Leaf
variable {h : Host e} (x : Leaf h)
abbrev q := pairQuery x.v
abbrev gens := Core.generators x.q x.core
theorem active : ¬ x.q.trivial := fun h => h.elim x.v.pair.left x.v.pair.right
theorem stops : ¬ Core.Divides x.q := by
  rintro ⟨r,e⟩
  have hs : x.q.A.findCore = .inl x.core := x.chosen
  rw [hs] at e
  contradiction
end Leaf

def Shows (E : Test e) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Host e), Host.Shown Γ x →
    ∀ (v : ∀ i, Leaf (x i)) (l : α → Script) (y : α → Bits),
      (∀ i, E (x i) (v i).v (v i).core (l i) (y i)) →
      Word Γ (fun i => (v i).q.word) → PermList Γ (fun i => (v i).gens) → Plays Γ l y

inductive Route (E : Test e) (h : Host e) : Jobs.Transport.Query → Script → Bits → Prop where
  | zero (q : Jobs.Transport.Query) (hz : q.trivial) : Route E h q [] q.trivialReply
  | block (s : WideSplit.Scene) (hd : s.d = h.x.d) : Route E h s.parent s.events s.word
  | stop (x : Leaf h) {l y} (ok : E h x.v x.core l y) : Route E h x.q l y

def rule (E : Test e) (h : Host e) : Stack.Rule :=
  fun w l y => ∃ q, w = q.word ∧ Route E h q l y

namespace Route
variable {E : Test e} {h : Host e} {q : Jobs.Transport.Query} {l : Script} {y : Bits}
    (r : Route E h q l y)
include r

theorem empty (p : q.trivial) : l = [] ∧ y = q.trivialReply := by
  cases r with
  | zero => exact ⟨rfl,rfl⟩
  | block s => exact (p.elim s.pair.left s.pair.right).elim
  | stop x => exact (x.active p).elim

theorem data (p : ¬q.trivial) : q.d = h.x.d ∧ q.N.points.Nodup := by
  cases r with
  | zero _ hz => exact (p hz).elim
  | block s hd => exact ⟨hd,s.c.ordered⟩
  | stop x => exact ⟨rfl,x.ordered⟩

theorem blocks (p : ¬q.trivial) (g : Core.Divides q) :
    ∃ s : WideSplit.Scene, q = s.parent ∧ l = s.events ∧ y = s.word := by
  cases r with
  | zero _ hz => exact (p hz).elim
  | block s => exact ⟨s,rfl,rfl,rfl⟩
  | stop x => exact (x.stops g).elim

theorem stops (p : ¬q.trivial) (g : ¬Core.Divides q) :
    ∃ x : Leaf h, q = x.q ∧ E h x.v x.core l y := by
  cases r with
  | zero _ hz => exact (p hz).elim
  | block s => exact (g ⟨s.r,s.selected⟩).elim
  | stop x ok => exact ⟨x,rfl,ok⟩

end Route

end GI.LogSquared.Wide.Wire.Payload.Motion
end
