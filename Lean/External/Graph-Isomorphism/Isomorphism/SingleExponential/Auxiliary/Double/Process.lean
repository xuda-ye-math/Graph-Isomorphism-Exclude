module

public import Isomorphism.SingleExponential.Auxiliary.Double.Dispatch
public import Isomorphism.SingleExponential.Auxiliary.History.Start

@[expose] public section

/-!
# The balanced-history loop on the actual matrix packet

Initialize from a successful projection. At every iteration the record
contains the current algebra, the target and both ordered lift lists.
No bit of a future recursive answer is used to choose the next record.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {c : ℕ} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {v : ∀ i, (t i).Visit ((w i).Task c)}
    {r : ∀ i, (t i).Ready}

theorem Prepared.Dispatch.branch (p : α → Prop) (hp : Num Γ (fun i => bit (p i)))
    (yes : Prepared.Dispatch f (Γ.reindex (@Subtype.val α p)) (fun i => w i.val)
      (fun i => t i.val) (fun i => v i.val) (fun i => r i.val))
    (no : Prepared.Dispatch f (Γ.reindex (@Subtype.val α fun i => ¬p i)) (fun i => w i.val)
      (fun i => t i.val) (fun i => v i.val) (fun i => r i.val)) :
    Prepared.Dispatch f Γ w t v r where
  advance := cases_word hp yes.advance no.advance
  final z hz := Components.branch p hp
    (yes.final (fun i => z i.val) (fun i => hz i.val))
    (no.final (fun i => z i.val) (fun i => hz i.val))

abbrev Process (c : ℕ) :=
  ∀ (w : Site) (_ : Displayed w.x) (h : w.Prepared), h.Visit (w.Task c)

namespace Process

variable (s : Process c)

def continueAt : Continuation c := fun w d h => h.result (s w d h)

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : Components.entries.Steps c} (t : ∀ i, (w i).Prepared), Input f Γ w d →
    (∀ i, (w i).start (d i) = .done (t i)) → Prepared.Visible Γ w t →
    ∀ r : ∀ i, (t i).Ready, Word Γ (fun i => (t i).packet (r i)) →
    Prepared.Dispatch f Γ w t (fun i => s (w i) (d i) (t i)) r

theorem final_packet (hs : Renders s) (t : ∀ i, (w i).Prepared) (u : Input f Γ w d)
    (hit : ∀ i, (w i).start (d i) = .done (t i)) (a : Prepared.Visible Γ w t) :
    Word Γ (fun i => (t i).packet ((t i).last (s (w i) (d i) (t i)))) := by
  refine Prepared.iterate t (fun i => s (w i) (d i) (t i)) (fun i => (t i).packet)
    a.initial a.rank a.capacity (fun i => (t i).packet_size) ?_
  intro β Δ e inc b hb
  exact (hs (fun i => t (e i)) (u.weaken inc) (fun i => hit (e i)) (a.weaken inc) b hb).advance

theorem renders (hs : Renders s) : s.continueAt.Renders := by
  intro α Γ w d f t u hit a
  let v (i) := s (w i) (d i) (t i)
  have h := hs t u hit a (fun i => (t i).last (v i)) (s.final_packet hs t u hit a)
  exact h.final (fun i => (t i).result (v i)) (fun i => (t i).final_instruction (v i))

abbrev solver := s.continueAt.program.routine.solver

theorem physical (hs : Renders s) : Physical s.solver :=
  s.continueAt.physical (s.renders hs)

end Process
end GI.RAM.Auxiliary.SingleExponential.Double.Site
