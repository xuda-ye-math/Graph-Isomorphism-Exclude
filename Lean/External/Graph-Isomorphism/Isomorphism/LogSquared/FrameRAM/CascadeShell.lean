module

public import Isomorphism.LogSquared.FrameRAM.CascadeBind

@[expose] public section

/-! # Carrying a shared panel header on every internal request -/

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

structure Shell where
  header : Bits
  factor : ℕ

namespace Shell
variable (h : Shell)

def stamp (x : Ticket) : Ticket :=
  ⟨h.header ++ x.arg, x.post, x.possible, h.factor * x.fee⟩

abbrev usePolicy (f : Policy) : Policy := fun t => f (h.stamp t)

theorem bill (l : List Ticket) :
    debit (l.map h.stamp) = h.factor * debit l := by
  rw [debit,List.map_map,debit,← List.sum_map_mul_left]
  rfl

theorem unstamp (f : Policy) (l : List Ticket) {w v : Bits} {b : Bool}
    (seen : Served (dialogue f (l.map h.stamp)) w b v) :
    ∃ u, Served (dialogue (h.usePolicy f) l) w b u ∧
      ∀ y : Bits, let x := report y b u
                  (if x.headD false then true :: true :: (h.header ++ x.drop 2) else x) =
                    report y b v := by
  induction l generalizing w with
  | nil =>
    cases seen
    exact ⟨_,Served.endOf _,fun _ => rfl⟩
  | cons t l ih =>
    rw [List.map_cons,dialogue,List.map_cons] at seen
    cases seen with
    | ask => exact ⟨_,Served.ask _ _ _,fun _ => rfl⟩
    | read _ _ prev =>
      obtain ⟨u,hx,e⟩ := ih prev
      exact ⟨u,Served.read _ _ hx,e⟩

variable {s : α → List Ticket} {y : α → Bits} {f : α → Policy} {p : α → Shell}

theorem stage (w : Word Γ (fun i => (p i).header))
    (a : Stage Γ (fun i => dialogue ((p i).usePolicy (f i)) (s i)) y) :
    Stage Γ (fun i => dialogue (f i) ((s i).map (p i).stamp)) y := by
  intro β Δ e inc γ j t v b seen ht
  choose u ok eq using fun i => (p (e (j i))).unstamp (f (e (j i))) (s (e (j i))) (seen i)
  have z := a inc j ok ht
  have q := (w.weaken inc).reindex j
  exact (z.iteTop ((Word.bit _ true).append ((Word.bit _ true).append
    (q.append (z.drop (Num.const _ 2))))) z).congr (fun i => eq i _)

end Shell
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
