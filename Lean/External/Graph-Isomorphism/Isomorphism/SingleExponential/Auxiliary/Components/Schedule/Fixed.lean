module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Cases
public import Isomorphism.SingleExponential.Auxiliary.Components.LoneRAM
public import Isomorphism.SingleExponential.Auxiliary.Double.Program

@[expose] public section

/-!
# A single fixed child on the retained labels

The current frame already displays an alternating series on these
letters. The child has exactly its subgroup and an equal ordered
generator list. Hence a strict dimension decrease suffices.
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

namespace FixedCase

variable {c : ℕ}

section

variable {w : Site} {a : Part w} (t : FixedCase a.q w.j.dimension) (d : Displayed w.x)

abbrev entry := t.B.entry a.q.D a.q.π a.q.inj a.q.gens a.q.top

include d in
theorem series : Series t.entry.G := by
  let : Finite w.j.charged.G := w.j.charged.D.finite
  change Series w.x.K
  cases d with
  | trivial _ => exact Series.trivial _
  | product _ _ h _ _ _ _ => exact h.series.transport (actionEquiv w.x).symm

abbrev job := t.entry.job (t.series d)

theorem goal : (t.job d).charged.T = t.B.goal := t.entry.job_solutions _

theorem nonfull : (t.job d).charged.T ≠ Set.univ :=
  fun e => t.proper ((t.goal d).symm.trans e)

theorem drop : (t.job d).charged.M < w.j.charged.M :=
  Nat.mul_lt_mul_of_pos_left ((t.entry.job_dimension _).trans_lt t.smaller) (by decide)

abbrev frame := Relay.localFrame w.x (t.job d).charged.T (t.job d).charged.ht
  (t.job d).charged.M (t.job d).charged.hM

abbrev child := entries.ordinary (t.job d) (t.frame d)

def display : entries.normal (t.child d) := Relay.display w.x _ _ _ _ d

theorem inherited : w.x.size.Inherited (t.child d).size :=
  Frame.inherited w.x.K _ _ _ _ w.x le_rfl w.x.localList w.x.local_top

def answer (r : (t.child d).Restriction) : Nonfull w.goal :=
  (Return.result (t.frame d) rfl (t.nonfull d) r).weaken
    (a.keeps.trans (t.keep.trans (t.goal d).symm.subset))

def recover (r : (t.child d).Restriction) : w.x.Restriction :=
  returnTo w.x (t.answer d r)

def task : w.Task c := by
  refine ⟨.smaller (t.child d) (t.display d) (t.inherited d) (t.drop d) (t.recover d),?_⟩
  intro f j hj
  obtain rfl := List.mem_singleton.mp hj
  change (t.entry.job _).env ≤ w.j.env
  rw [Entry.job_env]
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end

variable {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c}
    {a : ∀ i, Part (w i)} {d : ∀ i, Displayed (w i).x}

theorem handles (t : ∀ i, FixedCase (a i).q (w i).j.dimension)
    (v : Site.Input f Γ w d) (h : Read Γ (fun i => (t i).entry)) :
    Site.Handles f Γ w (fun i => (t i).task (d i)) := by
  have u := h.job v.frame.degree (fun i => (t i).series (d i))
  have childView := entries.arrive f (fun i => (t i).job (d i))
    (fun i => (t i).frame (d i)) u v.frame.degree v.frame.budget v.frame.forest
    (fun _ => rfl) (fun _ => rfl)
  apply HandlesInstruction.smaller (entries.encoding f) (fun i => (w i).parent)
    (fun i => (t i).child (d i)) (fun i => (t i).display (d i))
    (fun i => (t i).inherited (d i)) (fun i => (t i).drop (d i))
    (fun i => (t i).recover (d i))
  · exact childView.restrict _ (v.masks.congr (fun i =>
      (Relay.masks (w i).x _ _ _ _ (d i)).symm))
  intro β e raw
  let y := fun i => (t (e i)).child (d (e i))
  let r := fun i => (entries.contract f).ruling (y i) ((t (e i)).display (d (e i)))
  have body := (Replay.payload raw).congr fun i =>
    (congrArg Replay.body (Relay.verdict_eq (y i) (r i))).trans (Relay.body (y i).frame (r i))
  have z := Return.restore (p := fun i => (w (e i)).j.charged) (fun i => (w (e i)).x)
    (fun i => (t (e i)).answer (d (e i)) (r i))
    (v.frame.degree.reindex e) (v.frame.coset.reindex e) body
  exact z.congr fun i => (Relay.verdict_eq (w (e i)).parent
    ((t (e i)).recover (d (e i)) (r i))).symm

end FixedCase

end GI.RAM.Auxiliary.SingleExponential.Components
