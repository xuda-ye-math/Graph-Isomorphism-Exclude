module

public import Isomorphism.LogSquared.ReplayRAM.Invoke

@[expose] public section

/-! # Return the exact recursive trace after discharging local services -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Gate

variable {ok : Trace → Prop} {k : ℕ} (G : Gate ok k) (c : Program)

variable {x : Trace} {n t : ℕ} {p l : List Event} {z q r : Bits}

theorem traverse (hx : ok x) (supply : Service k c x n)
    (h : p ++ l = x.events) (ht : G.fee x n ≤ t) :
    ∃ z, G.Wait c x p l z n ∧ Stream (G.next c) k x.d t x.answer (Event.calls l) z := by
  induction l generalizing p with
  | nil => exact ⟨_,G.leave c rfl,.done⟩
  | cons a l ih =>
    have h' : (p ++ [a]) ++ l = x.events := by rw [List.append_assoc]; exact h
    obtain ⟨z,w,tail⟩ := ih h'
    rcases a with ⟨b,q,r⟩
    cases b with
    | true => exact ⟨_,G.continued c hx supply h h' w,tail⟩
    | false =>
      rw [Event.child_eq]
      refine ⟨_,G.leave c rfl,.ask (w := x.saved p) ?_ ?_ tail⟩
      · have sz := x.storage h
        unfold fee at ht
        omega
      · exact G.live c hx h' w ht (G.add x p l ⟨false,q,r⟩ h) (Nat.le_add_left _ _)

theorem beginRun (hx : ok x) (supply : Service k c x n) (ht : G.fee x n ≤ t) :
    ∃ z, Charge (G.first c) (k+1) (header x.d x.body) z t ∧
      Stream (G.next c) k x.d t x.answer (Event.calls x.events) z := by
  obtain ⟨z,w,s⟩ := G.traverse c hx supply (p := []) (l := x.events) rfl ht
  exact ⟨z,G.live c hx rfl w ht (G.start x) (Nat.le_add_right _ _),s⟩
end Gate

end GI.LogSquared.Replay
end
