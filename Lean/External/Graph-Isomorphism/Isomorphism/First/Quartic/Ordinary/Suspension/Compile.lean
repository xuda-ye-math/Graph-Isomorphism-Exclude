module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Nested

@[expose] public section

/-!
# Expanding an arbitrary synchronous evaluation

Only the log determines which local actions are composed. A fixed
syntactic multiplier pays for path compilation. The cost for internal
children is charged once per occurrence in the original trace.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

variable (c : Control k) (hs : Ready k d s) {l : List Call} {h : Head} {x y : Bits} {n : ℕ}

include hs in
theorem path_solves
    (p : Path (channel k d) (compiled k B).resume (h.code k B) (h.store k d)
      (slot y) l n)
    (child : ∀ e ∈ l, e.child = true →
      Solves c B s (.start e.arg) e.reply e.log (scale B * e.cost + 1))
    (ext : ∀ e ∈ l, e.child = false → e.log = [(e.arg,e.reply)] ∧ e.cost = 0) :
    Solves c B s h y (l.flatMap Call.log) (fuelOf B l n) := by
  induction l generalizing h n with
  | nil =>
    cases p with
    | done run =>
      rw [fuelOf,List.map_nil,List.sum_nil,Nat.add_zero]
      exact done hs run
  | cons e l ih =>
    cases p with
    | @ask _ _ _ _ w _ i j emit more =>
      have next := ih (h := .next e w) more
        (fun a ha => child a (List.mem_cons_of_mem _ ha))
        (fun a ha => ext a (List.mem_cons_of_mem _ ha))
      rw [List.flatMap_cons]
      cases hc : e.child with
      | false =>
        obtain ⟨he,hcost⟩ := ext e List.mem_cons_self hc
        rw [he,List.singleton_append]
        exact (outside (h := h) hs emit hc next).mono (by
          simp only [fuelOf,List.map_cons,List.sum_cons,cost,hcost,Nat.mul_zero]
          omega)
      | true =>
        exact (nested (h := h) hs emit hc (child e List.mem_cons_self hc) next).mono (by
          simp only [fuelOf,List.map_cons,List.sum_cons,cost]
          omega)

include hs in
theorem expand {log : Log} (tr : Trace k d B x y log n) :
    Solves c B s (.start x) y log (scale B * n + 1) := by
  induction tr with
  | @node x y l n m run _ outside budget ih =>
    have p := path_solves c hs (h := .start x) run.path ih outside
    exact p.mono ((fuel_le l n run.length_le).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ budget) _))

end GI.Quartic.OrdinaryRAM.Suspension
