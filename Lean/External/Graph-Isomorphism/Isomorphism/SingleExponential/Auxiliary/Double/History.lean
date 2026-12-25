module

public import GIReduce.Auxiliary.Common.Stationary
public import Isomorphism.SingleExponential.Auxiliary.Double.Program

@[expose] public section

/-!
# A bounded history loop with one final instruction

A record is frozen as soon as the next step would report an answer.
Only its successor is needed during the loop. A final read supplies
the unique instruction whose child requests are charged to this site.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {w : Site} {c : ℕ}

def Progress.resolve {Z : Type*} (next : Z → w.Task c) : w.Progress Z → w.Task c
  | .terminal r => w.terminal r
  | .probe p => p.task
  | .done a => next a

namespace Prepared

attribute [local instance] GI.Auxiliary.Projection.Common.finite

variable (h : w.Prepared) (v : h.Visit (w.Task c))

abbrev tick : h.Ready → h.Ready := Record.nextBalanced v
abbrev last := (h.tick v)^[h.initialRank] h.initial
abbrev result : w.Task c := (h.finish v).resolve id

theorem decided : Record.decision v (h.last v) = some (h.run v).output := by
  let _ := h.based
  exact Record.last v h.initial

def decode (x : Record.Exit (R := h.model) (A := h.route.cut.left)
    (B := h.route.cut.right) (n := w.j.n) h.route.answer (w.Task c)) : w.Progress (w.Task c) := by
  cases x with
  | done z => exact .done z
  | empty he => exact .terminal (w.reject (h.route.cut.empty he))
  | proper t =>
    change h.route.Left ⊕ h.route.Right at t
    exact .probe (t.elim h.route.first h.route.second)

def instruction (r : h.Ready) : Option (w.Task c) :=
  (Record.decision v r).map fun x => (h.decode x).resolve id

theorem final_instruction : h.instruction v (h.last v) = some (h.result v) :=
  congrArg (Option.map fun x => (h.decode (c := c) x).resolve id) (h.decided v)

variable {r : h.Ready}

theorem restarts {y : h.Ready} {lt : y.1 < r.1} (e : v r = .inr (.smaller y lt)) :
    h.tick v r = y ∧ h.instruction v r = none := by
  have eq := Record.smaller_decision v e
  exact ⟨eq.1,congrArg (Option.map fun x => (h.decode (c := c) x).resolve id) eq.2⟩

theorem returns (z : w.Task c) (e : v r = .inl z) :
    h.tick v r = r ∧ h.instruction v r = some z := by
  have eq := Record.done_decision v e
  exact ⟨eq.1,congrArg (Option.map fun x => (h.decode (c := c) x).resolve id) eq.2⟩

theorem rejects (he : h.route.answer = ∅) (e : v r = .inr (.empty he)) :
    h.tick v r = r ∧
    h.instruction v r = some (w.terminal (w.reject (h.route.cut.empty he))) := by
  have eq := Record.empty_decision v e
  exact ⟨eq.1,congrArg (Option.map fun x => (h.decode (c := c) x).resolve id) eq.2⟩

theorem projects (t : h.route.Left ⊕ h.route.Right) (e : v r = .inr (.proper t)) :
    h.tick v r = r ∧
    h.instruction v r = some (t.elim h.route.first h.route.second).task := by
  have eq := Record.proper_decision v e
  exact ⟨eq.1,congrArg (Option.map fun x => (h.decode (c := c) x).resolve id) eq.2⟩

section

variable {α : Type} {Γ : Context α} {w : α → Site} (h : ∀ i, (w i).Prepared)
    (v : ∀ i, (h i).Visit ((w i).Task c))

theorem iterate (code : ∀ i, (h i).Ready → Bits) {bound : α → ℕ}
    (initial : Word Γ (fun i => code i (h i).initial))
    (rank : Num Γ (fun i => (h i).initialRank)) (hb : Num Γ bound)
    (small : ∀ i r, (code i r).length ≤ bound i)
    (step : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ i, (h (e i)).Ready, Word Δ (fun i => code (e i) (r i)) →
      Word Δ (fun i => code (e i) ((h (e i)).tick (v (e i)) (r i)))) :
    Word Γ (fun i => code i ((h i).last (v i))) := by
  let r := fun i k => ((h i).tick (v i))^[k] (h i).initial
  let y := fun i k => code i (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => y t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have cur : Word Δ (fun t => y t.1 t.2) := Word.input Δ none
  apply Word.iterate (v := y) initial rank _ hb (fun _ _ _ => small _ _)
  apply (step inc (fun t => r t.1 t.2) cur).congr
  intro t
  unfold y r
  rw [Function.iterate_succ_apply']

end
end Prepared
end GI.RAM.Auxiliary.SingleExponential.Double.Site
