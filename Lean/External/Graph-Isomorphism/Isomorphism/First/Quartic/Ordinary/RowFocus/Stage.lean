module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Cell
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Recover

@[expose] public section

/-!
# The complete marked-stage script

The grid is filled in row order. Its binary cover representation
feeds the compatibility check and the projected call. If this call
is interrupted the unanswered request is the next event, while a
completed call is lifted to a cover coset before returning.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Port r}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    {p : α → GI.Bound.Monomial}

structure MarkedData (Γ : Formula.Context α) {d : α → ℕ}
    (t : ∀ i, Linked.Input (d i) (m i) (s i) (k i) (n i) (G i) (Q i))
    (D : ∀ i, (t i).Marked (l i) (a i) (B i)) : Prop where
  data : Focus.Data Γ t
  count : Num Γ l
  split : TableLocal.Given Γ (fun i => (t i).numbered) (fun i => (D i).fit.split)
  probe : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ u : ∀ b, Fin (k (e b)), Num Δ (fun b => (u b).val) →
      Focus.Probe Δ (fun b => (D (e b)).mark.expanded)
        (fun b => (D (e b)).mark.index (u b)) (fun b => (D (e b)).probe (u b))

variable {D : ∀ i, (t i).Marked (l i) (a i) (B i)}
    [∀ i, DecidableEq (G i)]
    (H : ∀ i, Linked.Input.Marked.Access (t i) (l i) (x i).F (x i).c r (p i) (a i) (B i))
    (tables : TablesAt Γ x) (h : MarkedData Γ t D)

include tables h

theorem gather :
    Plays Γ (fun i => (x i).log (Linked.Input.gather ((D i).calls (x i).T (H i))))
      (fun i => matrix (t i)
        ((x i).output (Linked.Input.gather ((D i).calls (x i).T (H i))))) := by
  apply Plays.gather (j := fun i => (x i).j) (F := fun i => (x i).F)
    (c := fun i => (x i).c) h.data.rowCount (fun i => (t i).coverNumbered)
    (fun i => (D i).calls (x i).T (H i)) (fun i => (x i).f) (fun i => (x i).io)
  intro β Δ e r he u v hu hv
  exact cell (x := fun b => x (e b)) (D := fun b => D (e b))
    (fun b => H (e b)) (tables.pull e r he) (h.data.pull e r he) (h.count.pull e r he)
    u v hv (h.probe e ⟨r,he⟩ u hu)

theorem stage :
    Plays Γ (fun i => (x i).log ((D i).solve (x i).T (H i)))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output ((D i).solve (x i).T (H i)))) := by
  let p := fun i => Linked.Input.gather ((D i).calls (x i).T (H i))
  let M := fun i => (x i).output (p i)
  let q := fun i => (D i).recover (x i).T (H i) (M i)
  have run := (gather H tables h).bind (r := fun i => (x i).log (q i))
    (v := fun i => QuarticJoined.reply (t i).coverNumbered ((x i).output (q i)))
    (fun e hw => recover (x := fun b => x (e b)) (D := fun b => D (e b))
      (fun b => H (e b)) (tables.reindex e) (h.data.reindex e)
      (h.split.pull e id (fun _ _ => rfl)) hw)
  apply run.congr
  · intro i
    exact ((x i).log_bind (p i) ((D i).recover (x i).T (H i))).symm
  intro i
  rw [Port.output,Port.output,Linked.Input.Marked.solve,Query.run_bind]

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

