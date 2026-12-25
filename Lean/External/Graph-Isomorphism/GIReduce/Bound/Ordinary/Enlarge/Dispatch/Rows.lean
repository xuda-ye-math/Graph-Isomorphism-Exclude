module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Active

@[expose] public section

/-!
# The middle job of the S2 layer

Correctness of the restoration service is required only for
reached callbacks which did not close at their own top. The
returned value satisfies the original dependent job contract.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (hd : 5 ≤ d) {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Resources a r c j)

variable (recursiveCalls : ∀ q : s.Child w hd,
      Query (fun y : F.Request c => y.val.Reply) q.val.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

theorem callback_mass (models : GI.CFSG.Factors) :
    ((s.callbacks w ord hd T U recursiveCalls f).map (fun q => q.val.frame.taskMass)).sum ≤
      2 * (20480 * F.activeMass b) :=
  (Query.map_sum_le _ _ _ (fun q _ => (s.source w).ticket_classified models b
    (s.contains w) q.val)).trans
    (Nat.mul_le_mul_right _ (s.callback_count w ord hd T U recursiveCalls f))

theorem rows_short :
    Tables.Compact (j.degree+j.degree) ((s.rowsQuery w ord hd T U recursiveCalls).run f) :=
  s.intersect_short w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f

theorem rows_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (s.rowsQuery w ord hd T U recursiveCalls).requests f, y.val.Good (f y))
    (hr : ∀ q ∈ s.callbacks w ord hd T U recursiveCalls f,
      (∀ y ∈ (recursiveCalls q).requests f, y.val.Good (f y)) → q.val.job.Good ((recursiveCalls q).run f)) :
    (Stage.Job.rows (s := s) w).Good ((s.rowsQuery w ord hd T U recursiveCalls).run f) := by
  apply s.intersect_exact w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f ht hp hf
  intro q hq hg
  apply F.exit_exact q.frame hd r.operation (s.child_controls w q).1 (s.child_bits w ord U q)
    (fun h => recursiveCalls ⟨q,h⟩) f hg
  exact fun h => hr ⟨q,h⟩ ((s.mem_callbacks w ord hd T U recursiveCalls f _).mpr hq)

theorem rows_priced (hp : T.Priced) {work calls : ℕ}
    (hr : ∀ q ∈ s.callbacks w ord hd T U recursiveCalls f,
      (recursiveCalls q).localCost f ≤ work ∧ ((recursiveCalls q).requests f).length ≤ calls) :
    (s.rowsQuery w ord hd T U recursiveCalls).localCost f ≤
      4 * fee j a r.operation + (Paired.work r (inputPower a)).eval (Scales.mk d).F j.measure +
        2 * ((exitWork a r.operation).eval (Scales.mk d).F j.measure + work) ∧
    ((s.rowsQuery w ord hd T U recursiveCalls).requests f).length ≤
      (Input.linkedCalls r (inputPower a)).eval (Scales.mk d).P j.measure + 2 * (1 + calls) := by
  apply s.intersect_priced w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f hd hp
  intro q hq
  obtain ⟨hl,hc⟩ := F.exit_priced q.frame hd r.operation (s.child_controls w q).1
    (s.child_bits w ord U q) (fun h => recursiveCalls ⟨q,h⟩) f
    (fun h => hr ⟨q,h⟩ ((s.mem_callbacks w ord hd T U recursiveCalls f _).mpr hq))
  exact ⟨hl.trans (Nat.add_le_add_right (s.child_work w ord hd r.operation q) _),hc⟩

end GI.Faithful.Ordinary.Frame.Stage
