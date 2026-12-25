module

public import Isomorphism.SingleExponential.Auxiliary.Components.Send

@[expose] public section

/-!
# Replaying the return from a table of movements

The archive retains one reply for each request, in row-major order.
A table lookup first undoes the numbering of the requested pair. It
then appends the stored movement to the representative alone.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Round

variable {c : ℕ}

section

variable {w : Site} (a : Round w) (f : entries.Steps c)

abbrev responses : a.Replies := fun k =>
  (entries.contract f).probeAnswer (entries.ordinary w.j w.x)
    (a.issue (a.position k).1 (a.position k).2 c)

abbrev wire (p : a.o.Index × a.o.Index) (r : a.Packet p) :=
  Solvable.reply (a.task p.1 p.2).e.u r.answer

theorem recovered (S : SmallTable.Solver) (hc : 2 ≤ c) (i j : a.o.Index) :
    Adaptive.output (entries.contract f)
      ((a.batch S hc).job (entries.contract f) (finProdFinEquiv (i,j))) =
    a.wire (i,j) (a.read (a.responses f) i j) :=
  (Grid.output (A := a.Packet) (a.responses f) a.wire i j).symm

end

variable {α : Type} {Γ : Context α} {w : α → Site} {a : ∀ i, Round (w i)}
    {f : entries.Steps c}

abbrev Archive (f : entries.Steps c) (Γ : Context α) (a : ∀ i, Round (w i))
    (S : SmallTable.Solver) (hc : 2 ≤ c) :=
  BatchRAM.Replies (entries.contract f) Γ (x := fun i => entries.ordinary (w i).j (w i).x)
    (fun i => (a i).batch S hc)

namespace Ready

variable (h : Ready Γ a) (v : Visible (entries.encoding f) Γ
    (fun i => entries.ordinary (w i).j (w i).x))
    (S : SmallTable.Solver) (hc : 2 ≤ c)
include h v

theorem table (r : Archive f Γ a S hc) :
    SmallTable.Visible Γ (fun i => (a i).problem ((a i).responses f)) := by
  refine ⟨v.degree,v.budget,h.rows,h.labels,h.action,?_⟩
  intro β Δ g hg j k hj hk
  have t := (h.atPair hg j k hj hk).1
  have log : Archive f Δ (w := w ∘ g) (fun i => a (g i)) S hc :=
    r.pull g hg.port hg.value
  have index := hk.add ((h.rows.weaken hg).mul hj)
  have z := BatchRAM.get log (fun i => finProdFinEquiv (j i,k i)) index
  have out := z.congr (fun i => (a (g i)).recovered f S hc (j i) (k i))
  exact Solvable.shift (fun i => (a (g i)).q.u)
    (fun i => ((a (g i)).o.K (j i)).subtype)
    (fun i => (a (g i)).q.transporter (a (g i)).o (j i) (k i))
    (fun i => ((a (g i)).read ((a (g i)).responses f) (j i) (k i)).answer)
    (v.degree.weaken hg) t out

theorem restore (r : Archive f Γ a S hc) :
    Word Γ (fun i => verdict (entries.ordinary (w i).j (w i).x)
      ((a i).back ((a i).responses f) S)) := by
  have ht := S.physical (h.table v S hc r)
  have z := Return.restore (p := fun i => (w i).j.charged) (fun i => (w i).x)
    (fun i => ((a i).q.resolve (a i).o ((a i).cells ((a i).responses f)) (a i).hf S).weaken
      (a i).keeps) v.degree v.coset ht
  exact z.congr fun i => (Relay.verdict_eq (entries.ordinary (w i).j (w i).x)
    ((a i).back ((a i).responses f) S)).symm

theorem handles :
    HandlesInstruction (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x)
      (fun i => (a i).instruction S hc) := by
  apply HandlesInstruction.batch (entries.encoding f) (fun i => (a i).batch S hc)
    (h.rows.mul h.rows)
  · intro β g j hj
    exact ((h.reindex g).send (v.reindex g) j hj).compare
  intro β g r
  exact (h.reindex g).restore (v.reindex g) S hc r

end Ready
end Round
end GI.RAM.Auxiliary.SingleExponential.Components
