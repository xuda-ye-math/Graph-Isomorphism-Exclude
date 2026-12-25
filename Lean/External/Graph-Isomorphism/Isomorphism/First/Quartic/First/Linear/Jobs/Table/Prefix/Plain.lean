module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Portion
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Wreath

@[expose] public section

/-!
# Wreath calls with no further auxiliary group

Every leaf of a labelled table asks a wreath question over its own
base. This interface only reads two cosets in that numbered action.
An external call and a call through a joint projection can therefore
use the same local procedure.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace SessionPort

variable {α β : Type} {Γ : Context α} {x : α → Session}

abbrev tag (x : Session) (w : WreathRequest x.d x.G) : x.Request :=
  ⟨w.overBase,w.allowed _ _⟩

structure Plain (Γ : Context α) (x : α → Session) (active : ∀ i, (x i).Request → Prop) : Prop where
  size : Num Γ (fun i => (x i).s)
  good : ∀ i q, active i q → q.val.Good (x i).s ((x i).f q)
  send : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ w : ∀ i, WreathRequest (x (e i)).d (x (e i)).G,
      (∀ i, active (e i) (tag _ (w i))) →
      Num Δ (fun i => (w i).q) →
      Word Δ (fun i => Pullback.coset (Blocks.number (x (e i)).R (w i).q) (w i).left) →
      Word Δ (fun i => Pullback.coset (Blocks.number (x (e i)).R (w i).q) (w i).right) →
      Plays Δ (fun i => (x (e i)).script (tag _ (w i)))
        (fun i => (x (e i)).response (tag _ (w i)))

variable {active : ∀ i, (x i).Request → Prop}

theorem Route.plain (h : Route Γ x active) : Plain Γ x active := by
  refine ⟨h.size,h.good,?_⟩
  intro β Δ e inc w live q left right
  exact h.send e inc (fun i => tag (x (e i)) (w i)) live
    ⟨q,Num.const Δ 0,PermList.empty _,
      left.congr (fun i => (padded (x (e i)).R (w i).left).symm),
      right.congr (fun i => (padded (x (e i)).R (w i).right).symm)⟩

theorem Plain.restrict (h : Plain Γ x active) (test : ∀ i, (x i).Request → Prop)
    (within : ∀ i q, test i q → active i q) : Plain Γ x test where
  size := h.size
  good i q hq := h.good i q (within i q hq)
  send e inc w hw := h.send e inc w (fun i => within (e i) _ (hw i))

theorem Plain.weaken (h : Plain Γ x active) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Plain Δ (fun i => x (e i)) (fun i => active (e i)) where
  size := h.size.pull e inc.port inc.value
  good i := h.good (e i)
  send f j w hw := h.send (e ∘ f) ⟨j.port ∘ inc.port,
    fun k b => (j.value (inc.port k) b).trans (inc.value k (f b))⟩ w hw

theorem Plain.reindex (h : Plain Γ x active) (e : β → α) :
    Plain (Γ.reindex e) (fun i => x (e i)) (fun i => active (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

end SessionPort
end GI.Quartic.TableRAM.Primitive

