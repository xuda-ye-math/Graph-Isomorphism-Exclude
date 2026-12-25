module

public import Isomorphism.LogSquared.LocalRAM.Record
public import Isomorphism.LogSquared.Feedback.Compose

@[expose] public section

/-!
# Adaptive composition of the three projections
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v
variable {B : Branch.{u,v,0}} {Q : Type} {A : Q → Type}
    (W : Wire B A) (P : B.Program A) (f : ∀ q, A q)
    {x root : B.Node} {R : Stack.Rule} {M : ℕ}

variable {calls more : List (B.Child x)} {qs rs : List Q} {l t : Script}

universe z
variable {Y Z : Type} {I : Type z} {Ans : I → Type}

def Capture (x : B.Node) (p : Query A Y) (calls : List (B.Child x)) (l : Script) :=
  Record W P f x calls (p.requests f) l

def outside (q : Q) : Script := [(false :: W.question q,W.answer q (f q))]

variable {W P f}

theorem Record.flatten (a : List I) {v : I → List (B.Child x)} {q : I → List Q}
    {s : I → Script} (h : ∀ i ∈ a, Record W P f x (v i) (q i) (s i)) :
    Record W P f x (a.flatMap v) (a.flatMap q) (a.flatMap s) := by
  induction a with
  | nil => exact .nil
  | cons i next ih =>
    simp only [List.flatMap_cons]
    exact (h i (List.mem_cons_self ..)).append
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem Capture.external (p : Query A Y) :
    Capture W P f x p [] (events p f (outside W f)) := by
  unfold Capture events
  induction p.requests f with
  | nil => exact .nil
  | cons q a ih =>
    exact (Record.probe q).append ih

variable {p : Query A Y}

theorem Capture.bind (g : Y → Query A Z) (h : Capture W P f x p calls l)
    (tail : Capture W P f x (g (p.run f)) more t) :
    Capture W P f x (p.bind g) (calls ++ more) (l ++ t) := by
  rw [Capture,Query.requests_bind]
  exact Record.append h tail

theorem Capture.substitute (p : Query Ans Y) (g : ∀ i, Query A (Ans i))
    {v : I → List (B.Child x)} {s : I → Script}
    (h : ∀ i ∈ p.requests (Query.induced g f), Capture W P f x (g i) (v i) (s i)) :
    Capture W P f x (p.substitute g) ((p.requests (Query.induced g f)).flatMap v)
      (events p (Query.induced g f) s) := by
  rw [Capture,Query.requests_substitute]
  exact Record.flatten _ h

end GI.LogSquared.Feedback.Local
end
