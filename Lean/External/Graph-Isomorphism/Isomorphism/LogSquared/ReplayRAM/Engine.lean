module

public import Isomorphism.LogSquared.ReplayRAM.Exit

@[expose] public section

/-! # A local interval reads only its packet or the last saved turn -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.Quartic.OrdinaryRAM.Regular.Layers (Script)

/-- A continuation may include local replies obtained between successive
recursive calls. Every suspension must expose the exact child word. -/
inductive Stream (p : Program) (k d n : ℕ) (a : Bits) : Script → Bits → Prop
  | done : Stream p k d n a [] (false :: a)
  | ask {q r w z : Bits} {l : Script} (bound : w.length ≤ n)
      (run : Charge p (k+1) (Deck.resumed w r) z n)
      (tail : Stream p k d n a l z) :
      Stream p k d n a ((q,r) :: l) (true :: (Driver.frame w ++ header d q))

/-- Both pieces of code are independent of the current transcript and depth. -/
structure Engine (ok : Deck → Prop) (k : ℕ) where
  first : Program
  next : Program
  fee : Deck → ℕ
  enter (x : Deck) : ok x → ∃ z, Charge first (k+1) (header x.d x.body) z (fee x) ∧
    Stream next k x.d (fee x) x.answer x.log z

namespace Engine
variable {ok : Deck → Prop} {k : ℕ} (E : Engine ok k) {x : Deck}

def lead : Code := ⟨E.first, .seq (unpack k) E.next⟩

def driver : Code := ⟨.seq E.lead.enter (stop k), .seq E.lead.resume (stop k)⟩

def rate (x : Deck) := 33*E.fee x+18+E.fee x

def Starts (x : Deck) (z : Bits) (e : Entry) : Prop :=
  ∀ s, ready k s → ∀ l, RunsTo (e.body E.lead) (e.input (regs k) s l)
    ((regs k).state s z l) (E.rate x)

theorem start (hx : ok x) : ∃ z, E.Starts x z (.start (header x.d x.body)) ∧
    Stream E.next k x.d (E.fee x) x.answer x.log z := by
  obtain ⟨z,charge,tail⟩ := E.enter x hx
  exact ⟨z,fun s h l => (local_run h l charge).mono (Nat.le_add_left _ _),tail⟩

theorem resume {w r z : Bits} (b : w.length ≤ E.fee x)
    (c : Charge E.next (k+1) (Deck.resumed w r) z (E.fee x)) :
    E.Starts x z (.resume r w) := by
  intro s h l
  exact ((unpack_run h l r w).within.seq (local_run h l c)).mono (by unfold rate; omega)

end Engine

end GI.LogSquared.Replay
end
