module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Certificate

@[expose] public section

/-!
# The trace of a refinement

The empty source finishes immediately. Otherwise the fragment
rectangle is tabulated once, each target receives a fresh child
call and the answers are merged in their original order.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

variable (D : Problem) {M K P Q : Subgroup D.H} {n : ℕ}

set_option maxHeartbeats 720000 in
theorem Covers.refine (e : Refinement M K P Q) (child : Scheme D.H P Q)
    (ih : Covers D n child) : Covers D n (.refine e child) := by
  intro hb hh ha I J _ _ L B c hl hr hc
  let := D.base.injective.decidableEq
  let := e.upper.member D.S
  have hn := hb.1
  have hp := hb.2
  have hx := entry_size D (.refine e child) hb hh ha L B c hl hr hc
  rw [LabelScheme.profile] at ha
  have hchild := refine_part ha
  rw [Scheme.expansion,← Nat.mul_assoc,← L.fragments_length] at hl
  rw [Scheme.expansion,← Nat.mul_assoc,← B.fragments_length] at hr
  let A := L.fragments e.reps
  let T := B.fragments e.reps
  have hA := A.original_bound child hl
  have hT := T.original_bound child hr
  let z : Refining D := ⟨I,J,L,B,c,M,K,P,Q,
    e,LabelScheme.profile D.base child⟩
  rw [worker,Scheme.run,refineStep,Scheme.nodes,Query.run,Query.requests]
  cases he : (L.fragments e.reps).rows with
  | nil =>
    have cert := Trace.done hx (initial (enter D) (finish D) (z.empty_step he))
    exact cert.raise (fixed_cost hn (L.volume_pos B) (Nat.le_add_right ..))
  | cons u us =>
    have hu : u ∈ (L.fragments e.reps).rows := by rw [he]; exact List.mem_cons_self
    let live : Refining.Selected D := ⟨z,u,us,he⟩
    let grid := z.table.run D.x.f
    have small : Small D.x.s grid := tabulate_small A T _ D.x.f
      (fun i _ j _ => e.lower.cell_compact D.S D.x.r D.x.t D.hd L B c i j D.x.f)
    let jobs := targets B Q e.reps
    let x := fun v => rect D.base (A.fiber Q u) (T.fiber Q v) grid
    let job := fun v => worker D child (A.fiber Q u) (T.fiber Q v) grid
    let y := fun v => wire D ((job v).run D.x.f)
    let q := fun v => (job v).requests D.x.f
    let w := fun v => (A.fiber Q u).volume (T.fiber Q v)
    let merge : Gather D := ⟨J × D.H,jobs,job⟩
    have count : jobs.length ≤ n^2 := by
      have h := (T.group_count Q).trans hT
      rw [pow_two]
      exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
    have size := batch_size x y jobs (refine_saved_size hh)
      (template_size hh hchild) count
      (fun v _ => rect_size D.base _ _ grid hn hp ((A.fiber_count Q u).trans hA)
        ((T.fiber_count Q v).trans hT) small)
      (fun v _ => reply_size D child hb (A.fiber Q u) (T.fiber Q v) grid)
    have each (v : J × D.H) (_ : v ∈ jobs) :
        Trace (steps D) (GI.RAM.First.Quartic.LabelStack.width n)
          (start (template (header D) z.child ++ x v)) (y v) (q v) (price n child.nodes (w v)) := by
      rw [template_append]
      exact ih hb hh hchild (A.fiber Q u) (T.fiber Q v) grid
        ((Nat.mul_le_mul_right _ (A.fiber_count Q u)).trans hl)
        ((Nat.mul_le_mul_right _ (T.fiber_count Q v)).trans hr) small
    have cert := refining (E := enter D) (F := finish D) (u := x) (v := y) (w := w)
      (l := q) (a := child.nodes) (t := e.reps.length) hn (L.volume_pos B) hx count
      (L.fragment_volume B Q e.reps hu) size (Refining.live_step live) (gather_step merge) each
    rw [Query.run_bind,Query.requests_bind]
    rw [← merge.log] at cert
    exact cert

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

