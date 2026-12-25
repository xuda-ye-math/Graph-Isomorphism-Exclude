module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Trace
public import Isomorphism.First.Quartic.Ordinary.Elementary.Events

@[expose] public section

/-!
# Compiling the exact preliminary-orbit transcript

The scheduler sees ordinary and preliminary tickets. There is no
interpreter for the ticket type in the physical machine. Matching the
two header forms on the visited path supplies a concrete channel
evaluation with the exact original fee.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary.Task GI.Faithful.Ordinary.OrbitSolver

namespace Orbit

universe n i

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    {B : GI.Tasks.Branch.{n,i,0}} {x : B.Node} {G : Type}
    (D : Routes B x G) (L : R.Bridge F C c)
    (P : B.Program (fun q : R.Request C => q.val.Reply)) (f : R.ShortAnswers C)

attribute [local instance] Routes.test

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

variable (W : Wire B (fun q : R.Request C => q.val.Reply))

def incoming : OrbitTicket F c G → Bits
  | .ordinary q => false :: W.question (L.up q)
  | .preliminary y =>
    if h : D.fits y then true :: W.input (B.next x (D.port y h).child) else []

def outgoing : OrbitTicket F c G → Bits
  | .ordinary q => W.answer (L.up q) (f (L.up q))
  | .preliminary y =>
    if h : D.fits y then
      W.output (B.next x (D.port y h).child) ((P.recall x (D.port y h).child).run f)
    else []

theorem event_words (t : OrbitTicket F c G) (h : D.allowed t) :
    ∃ e, events D L t = [e] ∧ incoming D L W t = W.ask x e ∧
      outgoing D L P f W t = W.reply P f x e := by
  cases t with
  | ordinary q => exact ⟨.inr (L.up q),rfl,rfl,rfl⟩
  | preliminary y =>
    change D.fits y at h
    refine ⟨.inl (D.port y h).child,?_⟩
    simp only [events,incoming,outgoing,dite_eq_left h]
    exact ⟨True.intro,rfl,rfl⟩

variable {α : Type} (Q : Query (OrbitTicket.Reply (F := F) (c := c) (G := G)) α)
    {m limit charge : ℕ} {r : Block} {input : Bits} {reply : α → Bits}

def path := Q.requests (D.answer L (P.recall x) f)

theorem compile
    (allowed : ∀ t ∈ path D L P f Q, D.allowed t)
    (runs : ∀ w : Bits, w.length ≤ limit →
      ∃ n, Eval (schedule m d (incoming D L W) (outgoing D L P f W)) r
        (held input w) (held (reply (Q.run (D.answer L (P.recall x) f))) w)
        (path D L P f Q) n ∧ n ≤ charge) :
    Run W P f x m d r input (reply ((Q.substitute (D.send L (P.recall x))).run f))
      (D.actual L (P.recall x) f Q) ((Q.substitute (D.send L (P.recall x))).requests f)
      limit charge := by
  have e := from_schedule W P f x (events D L)
    (fun t ht => event_words D L P f W t (allowed t ht)) runs
  rw [children,queries] at e
  rw [Query.run_substitute,Query.requests_substitute]
  exact e

end Orbit
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
