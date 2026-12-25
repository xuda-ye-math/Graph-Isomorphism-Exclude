module

public import Isomorphism.LogSquared.ReplayRAM.Signal

@[expose] public section

/-! # A finite choice of three programs for a tagged traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

structure Gate (ok : Trace → Prop) (k : ℕ) where
  init : Program
  turn : Program
  more : Program
  a : ℕ
  b : ℕ
  C : ℕ
  e : ℕ
  D : ℕ
  g : ℕ
  start (x : Trace) : Charge init (k+1) (header x.d x.body) (x.saved [])
    (LogSquaredBudget a b x.body.length x.d)
  step (x : Trace) : ok x → ∀ p l, p ++ l = x.events →
    Charge turn (k+1) (x.saved p) (x.signal p l) (C*x.full.space^e)
  add (x : Trace) (p l : List Event) (z : Event) : p ++ z :: l = x.events →
    Charge more (k+1) (Deck.resumed (x.saved p) z.r) (x.saved (p ++ [z]))
      (D*(3*x.full.space+3)^g)

theorem gate (ok : Trace → Prop) (k : ℕ) (h : Trace.Visible ok) : Nonempty (Gate ok k) := by
  obtain ⟨i,a,b,init⟩ := Deck.start
  obtain ⟨t,C,e,turn⟩ := Transform.program
    (x := fun c : Trace.Mark ok => c.x.saved c.pre)
    (y := fun c => c.x.signal c.pre c.rem) (fun d hw => Trace.step h d hw)
  obtain ⟨u,D,g,add⟩ := Transform.program
    (x := fun z : Deck × Script × Bits × Bits => Deck.resumed (z.1.saved z.2.1) z.2.2.2)
    (y := fun z => z.1.saved (z.2.1 ++ [z.2.2])) (fun d hw => Deck.advance d hw)
  refine ⟨i (k+1),t (k+1),u (k+1),a,b,C,e,D,g,?_,?_,?_⟩
  · exact fun x s hs hc => init _ x.full s hs hc.1 hc.2.1 hc.2.2
  · intro x hx p l hp s hs _
    exact (turn _ ⟨x,hx,p,l,hp⟩ s hs).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.storage hp) _))
  intro x p l z h s hs _
  simp only [Trace.saved,List.map_append,List.map_cons,List.map_nil]
  exact (add _ (x.full,p.map Event.code,z.code) s hs).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.full.resume_size (x.split h)) _))

end GI.LogSquared.Replay
end
