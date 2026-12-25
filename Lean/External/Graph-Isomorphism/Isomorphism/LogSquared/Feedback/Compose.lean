module

public import Isomorphism.LogSquared.Feedback.Events
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Replay rules for adaptive composition

The continuation learns only the encoded value of the first stage.
Substituting another program changes the script of each occurrence to
the sequence of exchanges that answered it.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

universe u v w z u' v'
variable {ι : Type} {Γ : Formula.Context ι}
    {Q : ι → Type u} {R : ι → Type u'}
    {A : ι → Type w} {B : ι → Type z}
    {Reply : ∀ i, Q i → Type v} {Response : ∀ i, R i → Type v'}
    {p : ∀ i, Query (Reply i) (A i)}
    {f : ∀ i, ∀ q, Reply i q} {script : ∀ i, Q i → Script}

theorem replay_bind (p : ∀ i, Query (Reply i) (A i))
    (g : ∀ i, A i → Query (Reply i) (B i)) (code : ∀ i, A i → Bits)
    (out : ∀ i, B i → Bits)
    (first : Plays Γ (fun i => events (p i) (f i) (script i))
      (fun i => code i ((p i).run (f i))))
    (next : ∀ {β : Type} (e : β → ι),
      Word (Γ.reindex e) (fun i => code (e i) ((p (e i)).run (f (e i)))) →
      Plays (Γ.reindex e)
        (fun i => events (g (e i) ((p (e i)).run (f (e i)))) (f (e i)) (script (e i)))
        (fun i => out (e i) ((g (e i) ((p (e i)).run (f (e i)))).run (f (e i))))) :
    Plays Γ (fun i => events ((p i).bind (g i)) (f i) (script i))
      (fun i => out i (((p i).bind (g i)).run (f i))) := by
  simp only [events_bind,Query.run_bind]
  exact first.bind next

theorem replay_substitute
    (r : ∀ i, ∀ q, Query (Response i) (Reply i q))
    (a : ∀ i, ∀ q, Response i q) (w : ∀ i, R i → Script) (out : ∀ i, A i → Bits)
    (h : Plays Γ
      (fun i => events (p i) (Query.induced (r i) (a i)) (fun q => events (r i q) (a i) (w i)))
      (fun i => out i ((p i).run (Query.induced (r i) (a i))))) :
    Plays Γ (fun i => events ((p i).substitute (r i)) (a i) (w i))
      (fun i => out i (((p i).substitute (r i)).run (a i))) := by
  simp only [events_substitute,Query.run_substitute]
  exact h

end GI.LogSquared.Feedback
end
