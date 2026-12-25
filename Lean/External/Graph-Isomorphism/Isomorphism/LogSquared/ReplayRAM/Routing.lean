module

public import Isomorphism.LogSquared.ReplayRAM.Traverse
public import Isomorphism.LogSquared.ReplayRAM.Graph

@[expose] public section

/-! # Interface for supplying the actual interleaved instructions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

structure Routing (A : Source) where
  path : Visit → List Event
  exact : ∀ v, Event.calls (path v) = (A.deck v).log

namespace Routing

variable {A : Source} (R : Routing A)

def trace (v : Visit) : Trace :=
  ⟨v.d,v.j.payload.encode,R.path v,(A.deck v).answer⟩

def occurs (x : Trace) : Prop := ∃ v, R.trace v = x

theorem outer (v : Visit) : (R.trace v).outer = A.deck v := by
  unfold trace Trace.outer
  dsimp only
  rw [R.exact]
  rfl

def Visible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (v : α → Visit),
    Num Γ (fun i => scale (v i).d) → Num Γ (fun i => (v i).d) →
    Word Γ (fun i => (v i).j.payload.encode) →
    Plays Γ (fun i => (R.path (v i)).map Event.code) (fun i => (A.deck (v i)).answer)

theorem visible (h : R.Visible) : Trace.Visible R.occurs := by
  intro α Γ x hx hw
  choose y hy using hx
  have hxy : x = fun i => R.trace (y i) := funext fun i => (hy i).symm
  subst x
  unfold Deck.input expanded header at hw
  obtain ⟨hp,w⟩ := readNat hw
  obtain ⟨hd,packet⟩ := readNat w
  exact h y hp hd packet

/-- Local calls use one dispatcher, possibly branching on the public tag. -/
structure Local (k : ℕ) where
  code : Program
  time : Visit → ℕ
  length : Visit → ℕ
  paid : Paid Visit.size Visit.d time
  sized : Paid Visit.size Visit.d length
  limit (v : Visit) (q r : Bits) : (⟨true,q,r⟩ : Event) ∈ R.path v → q.length ≤ length v
  run (v : Visit) : Gate.Service k code (R.trace v) (time v)

theorem fits (v : Visit) (q r : Bits)
    (h : (⟨false,q,r⟩ : Event) ∈ R.path v) : r.length ≤ (v.size+2)^5 := by
  apply A.reply_size v (q,r)
  rw [← R.exact]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

end Routing

end GI.LogSquared.Replay
end
