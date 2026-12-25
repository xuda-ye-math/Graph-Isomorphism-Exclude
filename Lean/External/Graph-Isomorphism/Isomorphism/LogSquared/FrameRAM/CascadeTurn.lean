module

public import Isomorphism.LogSquared.FrameRAM.CascadeSchedule

@[expose] public section

/-! # Stop issuing requests at the first empty batch answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}
variable {s : ∀ i, Cursor (a i) (l i) (k i) → List Ticket}
  {g : ∀ i, (a i).Filters (l i) (k i)}
section
variable {v : Node} {l : List v.v.P.I} {k : ℕ} (s : Cursor v l k → List Ticket) (g : v.Filters l k)
def atCalls (m : At v l k) : List Ticket :=
  match sweep (screens g) m.val with
  | none => []
  | some c => s (m,c)
abbrev running (n : ℕ) := v.output (sweep (screens g) n)
abbrev actual := (List.finRange (words l.length k).length).flatMap (atCalls s g)
end

theorem sweepTurn (h : Entry Γ a l) (op : Scheduled (a := a) (l := l) (k := k) Γ f s g) :
    Fold.Turn Γ (fun i => (words (l i).length (k i)).length)
      (fun i m => dialogue (f i) (atCalls (s i) (g i) m)) (fun i => running (g i)) := by
  intro β Δ e inc m hm hw
  let b := fun i => a (e i)
  let u := fun i => (b i).act
  let w := fun i => sweep (screens (g (e i))) (m i).val
  have H : Word Δ (fun i => (b i).output (w i)) := hw
  apply Plays.cases (P := fun i => w i = none) (Solvable.absent u w H)
  · apply (Plays.done (Word.bit _ false)).congr
    · intro i
      have z : sweep (screens (g (e i.val))) (m i.val).val = none := i.property
      simp only [atCalls,z]
      rfl
    intro i
    have z : sweep (screens (g (e i.val))) (m i.val).val = none := i.property
    change [false] = (a (e i.val)).output (sweep (screens (g (e i.val))) ((m i.val).val+1))
    rw [sweep_next _ (m i.val),z]
    rfl
  let d := @Subtype.val β (fun i => w i ≠ none)
  choose c hc using fun i : {i // w i ≠ none} => Option.ne_none_iff_exists'.mp i.property
  have sub : Inclusion Γ (Δ.reindex d) (e ∘ d) := ⟨inc.port,fun t i => inc.value t (d i)⟩
  have hc' : Word (Δ.reindex d) (fun i => (b (d i)).output (some (c i))) :=
    (H.reindex d).congr (fun i => congrArg (b (d i)).output (hc i))
  obtain ⟨_,hw'⟩ := Solvable.parts (fun i => u (d i)) (fun i => some (c i)) (h.degree.weaken sub) hc'
  have run := op sub (fun i => (m (d i),c i)) (hm.reindex d) hc'
  refine Plays.congr (l := fun i => dialogue (f (e (d i))) (s (e (d i)) (m (d i),c i)))
    (u := fun i => (b (d i)).output ((b (d i)).refineAt
      ((b (d i)).batch (l (e (d i))) (k (e (d i))) (m (d i)))
      (fun x => (g (e (d i)) (m (d i)) x).result) (some (c i)))) ?_ ?_ ?_
  rotate_left
  · intro i
    have z : sweep (screens (g (e (d i)))) (m (d i)).val = some (c i) := hc i
    change _ = dialogue (f (e (d i))) (atCalls (s (e (d i))) (g (e (d i))) (m (d i)))
    rw [atCalls,z]
  · intro i
    have z : sweep (screens (g (e (d i)))) (m (d i)).val = some (c i) := hc i
    change _ = (a (e (d i))).output (sweep (screens (g (e (d i)))) ((m (d i)).val+1))
    rw [sweep_next _ (m (d i)),z]
    rfl
  apply run.finish
  intro γ e' q
  exact sharedShift (fun i => u (d (e' i)))
    (fun i => ((b (d (e' i))).ambient (c (e' i))).subtype) (fun i => (c (e' i)).rep)
    (fun i => (g (e (d (e' i))) (m (d (e' i))) (c (e' i))).result.answer)
    ((h.degree.weaken sub).reindex e') (hw'.reindex e') q
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
