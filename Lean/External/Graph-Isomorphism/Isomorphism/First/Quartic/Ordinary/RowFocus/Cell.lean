module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Send
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Merge
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Expanded
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Gather
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Solve

@[expose] public section

/-!
# One matrix cell of a marked comparison

The second target label changes fastest. The table requests of every
probe stay in the original order, and the list of all their answers is
merged and compressed only after the last one has returned.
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

variable {D : ∀ i, (t i).Marked (l i) (a i) (B i)}
    [∀ i, DecidableEq (G i)]
    (H : ∀ i, Linked.Input.Marked.Access (t i) (l i) (x i).F (x i).c r (p i) (a i) (B i))
    (tables : TablesAt Γ x) (h : Focus.Data Γ t) (hl : Num Γ l)

variable (u v : ∀ i, Fin (k i)) (hv : Num Γ (fun i => (v i).val))
    (visible : Focus.Probe Γ (fun i => (D i).mark.expanded)
      (fun i => (D i).mark.index (u i)) (fun i => (D i).probe (u i)))

include tables hl hv visible

theorem branches :
    Plays Γ (fun i => (x i).log ((D i).branches (x i).T (H i) (u i) (v i)))
      (fun i => Focus.vector (t i).coverNumbered
        ((x i).output ((D i).branches (x i).T (H i) (u i) (v i)))) := by
  apply Plays.fill (Q := fun i => (x i).Task) (A := fun i q => q.val.Reply) hl
    (fun i => (t i).coverNumbered) (fun i => (D i).branch (x i).T (H i) (u i) (v i))
    (fun i => (x i).f) (fun i => (x i).io)
  intro β Δ e addr he z hz
  exact send (x := fun b => x (e b)) (D := fun b => (D (e b)).probe (u (e b)))
    (fun b => (D (e b)).expanded (H (e b))) (tables.pull e addr he)
    (visible.pull e addr he) (fun b => finProdFinEquiv (v (e b),z b))
    (indexPair (fun b => v (e b)) z (hl.pull e addr he) (hv.pull e addr he) hz)

include h in
theorem cell :
    Plays Γ (fun i => (x i).log ((D i).call (x i).T (H i) (u i) (v i)))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output ((D i).call (x i).T (H i) (u i) (v i)))) := by
  let z := fun i => (x i).output ((D i).branches (x i).T (H i) (u i) (v i))
  have run := branches H tables hl u v hv visible
  have finish := run.finish (v := fun i => QuarticJoined.reply (t i).coverNumbered
      (Linked.Input.Mark.combine (t i) (z i)))
    (fun e hw => (h.reindex e).combine (fun b => z (e b)) hw)
  apply finish.congr
  · intro i
    simp only [Port.log,Linked.Input.Marked.call,Query.requests,Query.requests_bind,
      List.append_nil]
  intro i
  simp only [Port.output,Linked.Input.Marked.call,Query.run,Query.run_bind]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

