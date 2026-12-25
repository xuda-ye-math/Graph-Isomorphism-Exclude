module

public import GIReduce.Query.Substitute
public import Isomorphism.First.Quartic.Ordinary.Layers.Script

@[expose] public section

/-!
# Ordered bit events for query trees

Keep multiplicities when changing labels and when a single request
is answered by another dialogue.
-/

set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular.Layers

universe u v w z u' v'
variable {Q : Type u} {Reply : Q → Type v} {A : Type w} {B : Type z}
    {R : Type u'} {Response : R → Type v'}

def events (p : Query Reply A) (f : ∀ q, Reply q) (script : Q → Script) : Script :=
  (p.requests f).flatMap script

theorem events_bind (p : Query Reply A) (g : A → Query Reply B)
    (f : ∀ q, Reply q) (script : Q → Script) :
    events (p.bind g) f script = events p f script ++ events (g (p.run f)) f script := by
  simp [events, Query.requests_bind]

theorem events_substitute (p : Query Reply A) (r : ∀ q, Query Response (Reply q))
    (f : ∀ i, Response i) (script : R → Script) :
    events (p.substitute r) f script =
      events p (Query.induced r f) (fun q => events (r q) f script) := by
  simp only [events, Query.requests_substitute, List.flatMap_assoc]

theorem events_singleton (p : Query Reply A) (f : ∀ q, Reply q) (code : Q → Bits × Bits) :
    events p f (fun q => [code q]) = (p.requests f).map code := by
  rw [events, ← List.map_eq_flatMap]

end GI.LogSquared.Feedback
