module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Small.Intersection

@[expose] public section

/-!
# Cost and recurrence data of one S2 projected intersection

The local expression is independent of a per-child estimate.
It charges each reached ordinary task exactly once. The number
and mass bounds apply to any service, including malformed replies.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Supply a r c j)
    (resolve : ∀ q : s.Ticket w, Query (fun y : F.Request c => y.val.Reply) q.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

theorem compareRows_price (hd : 5 ≤ d) (hp : T.Priced) :
    (s.compareRows w ord T U).localCost f ≤
      (Paired.work r (inputPower a)).eval (Scales.mk d).F j.measure ∧
    ((s.compareRows w ord T U).requests f).length ≤
      (Input.linkedCalls r (inputPower a)).eval (Scales.mk d).P j.measure := by
  let := ((s.left w).pair_injective (s.right w)).decidableEq
  exact (s.diagonal w).dispatch_priced T (s.options w ord U) ((s.left w).passes (s.right w))
    1 (s.offsetAction w)⁻¹ f hd hp

theorem descendants_length : (s.descendants w ord T U resolve f).length ≤ 2 :=
  ((s.left w).restore_price (s.right w) _ _ _).2

theorem descendants_mass (models : GI.CFSG.Factors) :
    ((s.descendants w ord T U resolve f).map (fun q => q.frame.taskMass)).sum ≤
      2 * (20480 * F.activeMass b) :=
  (s.source w).trace_mass b (s.contains w)
    (fun i => (s.source w).classified_size models b i (s.contains w)) _
    (s.descendants_length w ord T U resolve f)

theorem intersect_cost :
    (s.intersect w ord T U resolve).localCost f ≤
    4 * fee j a r.operation + (s.compareRows w ord T U).localCost f +
      ((s.descendants w ord T U resolve f).map (fun q => (resolve q).localCost f)).sum := by
  simp only [intersect,Query.localCost,Query.localCost_bind,Query.localCost_substitute,Nat.add_zero]
  have h := ((s.left w).restore_price (s.right w) (fee j a r.operation)
    ((s.compareRows w ord T U).run f) (fun q => (resolve q).run f)).1
  change (s.adjust w ord T U f).localCost (fun q => (resolve q).run f) ≤ _ at h
  change fee j a r.operation + ((s.compareRows w ord T U).localCost f +
    (((s.adjust w ord T U f).localCost (fun q => (resolve q).run f) +
      ((s.descendants w ord T U resolve f).map (fun q => (resolve q).localCost f)).sum)
        + fee j a r.operation)) ≤ _
  omega

theorem intersect_priced (hd : 5 ≤ d) (hp : T.Priced) {work calls : ℕ}
    (hr : ∀ q ∈ s.descendants w ord T U resolve f,
      (resolve q).localCost f ≤ work ∧ ((resolve q).requests f).length ≤ calls) :
    (s.intersect w ord T U resolve).localCost f ≤
      4 * fee j a r.operation + (Paired.work r (inputPower a)).eval (Scales.mk d).F j.measure +
        2 * work ∧
    ((s.intersect w ord T U resolve).requests f).length ≤
      (Input.linkedCalls r (inputPower a)).eval (Scales.mk d).P j.measure + 2 * calls := by
  obtain ⟨hw,hc⟩ := s.compareRows_price w ord T U f hd hp
  have hl := s.descendants_length w ord T U resolve f
  constructor
  · apply (s.intersect_cost w ord T U resolve f).trans
    apply Nat.add_le_add (Nat.add_le_add_left hw _)
    exact (Query.map_sum_le _ _ work (fun q h => (hr q h).1)).trans (Nat.mul_le_mul_right _ hl)
  rw [s.intersect_requests,List.length_append]
  exact Nat.add_le_add hc ((Query.flatMap_length_le _ _ calls (fun q h => (hr q h).2)).trans
    (Nat.mul_le_mul_right _ hl))

end GI.Faithful.Ordinary.Frame.Stage
