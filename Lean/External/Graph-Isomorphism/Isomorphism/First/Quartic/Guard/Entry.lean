module

public import Isomorphism.First.Quartic.Guard.Select
public import Isomorphism.First.Alternative.Direct.Entry
public import Isomorphism.First.Alternative.Direct.Intervals

@[expose] public section

/-!
# Quartic threshold at the stack entry

The choice of direct program is independent of the guard. A small entry
emits the direct reply. A large entry starts the supplied dialogue with
its original packet, stack suffix, private registers and memory. Resuming
a dialogue uses the original code and pays no further threshold cost.
-/

namespace GI.RAM.QuarticGuard

open GI.Quartic GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (registers inner scratch)

/-- Prefix the entry code once, leaving the resume code untouched. -/
def dispatch (finish : Program) (B : Driver.Code) : Driver.Code where
  enter := select finish B.enter
  resume := B.resume

variable {k d : ℕ} (x : Faithful.Input d)

theorem enter (s : State) (hs : (inner k).prepared d s) (tail : Bits)
    (finish : Program) (B : Driver.Code) {t : State} {m : ℕ}
    (run : RunsTo (if x.degree+2 ≤ requestScale d then finish else B.enter)
      (registers.state s x.payload.encode tail) t m) :
    RunsTo (dispatch finish B).enter (registers.state s x.payload.encode tail) t
      (200*(x.degree+2+d)^2 + m) :=
  select_run x.degree d ((Faithful.Payload.bodyCodec x.degree).put x.payload.data)
    (by simp [Driver.Registers.state,registers,Faithful.Payload.encode]; rfl) hs.2
    (fun i h₁ h₂ => scratch x s hs tail i (.inl ⟨h₁,h₂⟩)) run

variable (finish : Program) (B : Driver.Code)
    (f : ∀ y : (Faithful.layout d).Child x, y.val.Reply)

/-- The direct routine returns one encoded reply and incurs its own
charge, the threshold comparison and four stack-entry ticks. -/
theorem small_intervals (hsmall : x.degree+2 ≤ requestScale d)
    {a : x.Reply} {m : ℕ}
    (run : ∀ (s : State), (inner k).prepared d s → ∀ tail,
      RunsTo finish (registers.state s x.payload.encode tail)
        (registers.returned s (x.encodeReply a) tail) m) (w : ℕ) :
    Driver.Intervals registers (dispatch finish B) ((inner k).prepared d) (wire d)
      x f (.charge w (.done a)) (.start x.payload.encode)
      (4 + (200*(x.degree+2+d)^2 + m)) := by
  refine .charge _ (.done (n := 200*(x.degree+2+d)^2 + m) ?_)
  intro s hs _ tail
  apply enter x s hs tail finish B
  rw [ite_eq_left hsmall]
  exact run s hs tail

/-- A large entry pays for the comparison only in its initial interval. -/
theorem large_intervals (hlarge : requestScale d < x.degree+2)
    {q : Query (fun y : (Faithful.layout d).Child x => y.val.Reply) x.Reply} {m : ℕ}
    (h : Driver.Intervals registers B ((inner k).prepared d) (wire d)
      x f q (.start x.payload.encode) m) :
    Driver.Intervals registers (dispatch finish B) ((inner k).prepared d) (wire d)
      x f q (.start x.payload.encode) (200*(x.degree+2+d)^2 + m) := by
  apply h.prepend (B' := dispatch finish B) rfl
  intro s hs _ tail t n run
  apply enter x s hs tail finish B
  rw [ite_eq_right hlarge.not_ge]
  exact run

end GI.RAM.QuarticGuard
