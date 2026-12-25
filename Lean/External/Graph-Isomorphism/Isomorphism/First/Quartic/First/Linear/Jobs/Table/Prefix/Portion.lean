module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Ordered
public import GIReduce.Table.Fixed.Power.Resize

@[expose] public section

/-!
# Sending a request without materializing a padded presentation

The two cosets and the auxiliary list depend only on the numbered
action of the old group. In a power enlargement the semantic
generator list may acquire many redundant identities. The original
presentation still supplies the physical header of every request.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace SessionPort

variable {α β : Type} {Γ : Context α} {x : α → Session}

structure Payload (Γ : Context α) (x : α → Session) (w : ∀ i, (x i).Request) : Prop where
  count : Num Γ (fun i => (w i).val.problem.q)
  degree : Num Γ (fun i => (w i).val.extra.degree)
  gens : PermList Γ (fun i => (w i).val.extra.gens.map (w i).val.extra.group.subtype)
  left : Word Γ (fun i => Pullback.coset
    ((w i).val.problem.group (addAuxiliary (x i).R (w i).val.extra)).action (w i).val.problem.left)
  right : Word Γ (fun i => Pullback.coset
    ((w i).val.problem.group (addAuxiliary (x i).R (w i).val.extra)).action (w i).val.problem.right)

structure Route (Γ : Context α) (x : α → Session) (active : ∀ i, (x i).Request → Prop) : Prop where
  size : Num Γ (fun i => (x i).s)
  good : ∀ i q, active i q → q.val.Good (x i).s ((x i).f q)
  send : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ w : ∀ i, (x (e i)).Request, (∀ i, active (e i) (w i)) →
      Payload Δ (fun i => x (e i)) w →
      Plays Δ (fun i => (x (e i)).script (w i)) (fun i => (x (e i)).response (w i))

variable {active : ∀ i, (x i).Request → Prop}

theorem basic (h : Available Γ x active) : Route Γ x active := by
  refine ⟨h.degree,h.good,?_⟩
  intro β Δ e inc w live data
  have p := h.weaken inc
  exact h.port e inc.port inc.value w live
    (requestWord (fun i => (x (e i)).R) (fun i => (w i).val)
      ⟨data.count,p.degree,data.degree⟩ p.gens data.gens data.left data.right)

theorem Route.restrict (h : Route Γ x active) (test : ∀ i, (x i).Request → Prop)
    (within : ∀ i q, test i q → active i q) : Route Γ x test where
  size := h.size
  good i q hq := h.good i q (within i q hq)
  send e inc w hw := h.send e inc w (fun i => within (e i) _ (hw i))

theorem Route.weaken (h : Route Γ x active) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Route Δ (fun i => x (e i)) (fun i => active (e i)) where
  size := h.size.pull e inc.port inc.value
  good i := h.good (e i)
  send f j w hw := h.send (e ∘ f) ⟨j.port ∘ inc.port,
    fun k b => (j.value (inc.port k) b).trans (inc.value k (f b))⟩ w hw

end SessionPort

end GI.Quartic.TableRAM.Primitive

