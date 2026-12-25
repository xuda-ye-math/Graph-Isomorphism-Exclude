module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Series
public import Isomorphism.First.Caller.Primitive.Growth
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Running a sequence of compact table answers

Each update receives the original base and a numbered accumulator.
The update uses only the port occurrences inherited from the full
trace. The compact answer bound is independent of the prefix length.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

abbrev Session.Sequence (x : Session) := Series x.Request (fun q => q.val.Reply) x.Value

structure Available {α : Type} (Γ : Context α) (x : α → Session)
    (active : ∀ i, (x i).Request → Prop) : Prop extends Base Γ x where
  port : Handles Γ x active
  good : ∀ i w, active i w → w.val.Good (x i).s ((x i).f w)

variable {α β : Type} {Γ : Context α} {x : α → Session}

abbrev Ready (Γ : Context α) (x : α → Session) (D : ∀ i, (x i).Plan) :=
  Available Γ x (fun i => (x i).used (D i))

namespace Available

variable {active : ∀ i, (x i).Request → Prop} (h : Available Γ x active)

include h

theorem restrict (test : ∀ i, (x i).Request → Prop)
    (within : ∀ i q, test i q → active i q) : Available Γ x test where
  toBase := h.toBase
  port := fun e r he w hw => h.port e r he w (fun i => within (e i) _ (hw i))
  good i q hq := h.good i q (within i q hq)

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Available Δ (fun i => x (e i)) (fun i => active (e i)) where
  toBase := h.toBase.pull e inc.port inc.value
  port := fun f r hf w hw => h.port (e ∘ f) (r ∘ inc.port)
    (fun j b => (hf (inc.port j) b).trans (inc.value j (f b))) w hw
  good i := h.good (e i)

theorem reindex (e : β → α) :
    Available (Γ.reindex e) (fun i => x (e i)) (fun i => active (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

end Available

theorem ordered (z : ∀ i, (x i).Sequence)
    (h : Ready Γ x (fun i => (z i).all))
    (init : Word Γ (fun i => (x i).reply (z i).initial))
    (hn : Num Γ (fun i => (z i).n))
    (bound : ∀ i j, j ≤ (z i).n → Compact (x i).s ((z i).state (x i).f j))
    (update : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ a, Fin (z (e a)).n, Num Δ (fun a => (j a).val) →
      Word Δ (fun a => (x (e a)).reply ((z (e a)).state (x (e a)).f (j a).val)) →
      Ready Δ (fun a => x (e a)) (fun a => (z (e a)).turn (x (e a)).f (j a)) →
      Executes Δ (fun a => x (e a)) (fun a => (z (e a)).turn (x (e a)).f (j a))) :
    Executes Γ x (fun i => (z i).all) := by
  let n := fun i => (z i).n
  let value := fun i j => (x i).reply ((z i).state (x i).f j)
  let event := fun i j => (x i).visible ((z i).turn (x i).f j)
  have start : Word Γ (fun i => value i 0) := by
    apply init.congr
    intro i
    dsimp only [value,Series.state,Series.initialPart]
    rw [List.take_zero,(z i).nil]
    rfl
  have step : Fold.Turn Γ n event value := by
    intro γ Δ e inc j hj state
    have avail := (h.weaken inc).restrict (fun a => (x (e a)).used ((z (e a)).turn
      (x (e a)).f (j a))) (fun a => (z (e a)).included _ _)
    apply Plays.congr (update inc j hj state avail) (fun _ => rfl)
    intro i
    dsimp only [value,Session.result]
    rw [((z (e i)).update (x (e i)).f (j i)).1]
  have cap := Cap.fixed_power (h.degree.add (Num.const _ 2)) 7
  have run := Plays.fold (p := event) (u := value) start hn step cap (by
    intro i j hj
    exact Graph.FirstPlans.Frame.Layers.Primitive.display_length
      (x i).R _ (bound i j hj) (Nat.le_succ _) (Nat.le_add_left _ _))
  apply run.congr
  · exact fun i => (z i).visible (x i).f (x i).script
  · intro i
    dsimp only [value,Series.state]
    rw [(z i).full]

end GI.Quartic.TableRAM
