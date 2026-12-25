module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Recorded
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square

@[expose] public section

/-!
# Filling the ambient matrix in row-major order
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open Affine.Induced

namespace Board

variable (z : Board)

abbrev rows := z.C.reps.length
abbrev entry (i j : z.Row) := Solvable.reply z.b.u (z.C.entries z.cells i j)
abbrev packed := Batch.packed (fun i => Batch.packed (z.entry i))

end Board

namespace Recorded

variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {z : α → Board} (h : Recorded Γ T z)

variable (a b : ∀ i, (z i).Row)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include h ha hb

theorem localCell (g : HandlesPairs Γ z) :
    Plays Γ (fun i => (z i).s.trace ((z i).cell (a i) (b i)))
      (fun i => Solvable.reply (z i).u ((z i).cells (a i,b i)).data) := by
  let p := fun i => (z i).trivial (a i) (b i)
  apply Plays.cases (h.trivial a b ha hb)
  · let e := @Subtype.val α p
    have h0 := shortReply (h.last.child.reindex e) (fun i => (z (e i)).v)
      (fun i => (z (e i)).left (a (e i))) (fun i => (z (e i)).right (b (e i)))
      ((h.left a ha).reindex e) ((h.right b hb).reindex e)
    have he := fun i => (z (e i)).degenerate (a (e i)) (b (e i)) i.property
    exact (Plays.done h0).congr (fun i => (he i).1.symm)
      (fun i => congrArg (Solvable.reply (z (e i)).u) (he i).2.symm)
  let e := @Subtype.val α (fun i => ¬p i)
  let y := fun i => (z (e i)).request (a (e i)) (b (e i)) i.property
  have hw := fun i => (z (e i)).child_valid (a (e i)) (b (e i)) i.property (h.clean (e i))
  apply (g (Γ.reindex e) e id (fun _ _ => rfl) y
    ((h.left a ha).reindex e) ((h.right b hb).reindex e) hw).congr
  · exact fun i => (z (e i)).child_log (a (e i)) (b (e i)) i.property
  exact fun i => congrArg (Solvable.reply (z (e i)).u)
    ((z (e i)).child_answer (a (e i)) (b (e i)) i.property (h.clean (e i))).symm

theorem entry (g : HandlesPairs Γ z) :
    Plays Γ (fun i => (z i).s.trace ((z i).cell (a i) (b i)))
      (fun i => (z i).entry (a i) (b i)) := by
  apply (h.localCell a b ha hb g).finish
  intro β e hw
  exact lifted (h.data.reindex e) (fun i => (z (e i)).b.view) (h.reindex e).last
    (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e)
    (fun i => (z (e i)).cells (a (e i),b (e i))) hw

omit ha hb in
theorem grid (g : HandlesPairs Γ z) :
    Plays Γ (fun i => (z i).s.trace (z i).batch) (fun i => (z i).packed) := by
  let l := fun i a b => (z i).s.trace ((z i).cell a b)
  have all : Batch.Pairs Γ (n := fun i => (z i).rows) l (fun i => (z i).entry) := by
    intro β Δ e r he a b ha hb
    exact (h.pull e r he).entry a b ha hb (g.pull e r he)
  exact (Plays.square h.length all).congr (fun i => (z i).cell_log) (fun _ => rfl)

end Recorded

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
