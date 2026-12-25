module

public import GIMachine.Quartic.Solvable.Evaluate.Model

@[expose] public section

/-!
# A compressed stabilizer chain for evaluation

The accumulated product is multiplied on the left by the next orbit
representative. The residual therefore belongs to the next point
stabilizer. At the end it fixes the whole faithful domain.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

structure Cursor (M : Model) where
  gens : List M.v.G
  acc : M.v.G

namespace Cursor

variable {M : Model} (q : Cursor M) (g : M.v.G)

def rep (x : M.v.X) :=
  Sift.representative M.v.D.ρ x (Sift.orbitReps M.v.D.ρ x q.gens) (g * q.acc⁻¹)

def next (x : M.v.X) : Cursor M := ⟨M.v.D.fix x q.gens, q.rep g x * q.acc⟩

def walk (xs : List M.v.X) := xs.foldl (fun c x => next c g x) q

def block (i : ℕ) := q.walk g (M.v.D.points.take i)

theorem next_inside (x : M.v.X) (hg : g * q.acc⁻¹ ∈ listGroup q.gens) :
    g * (q.next g x).acc⁻¹ ∈ listGroup (q.next g x).gens := by
  change g * (q.rep g x * q.acc)⁻¹ ∈ listGroup (M.v.D.fix x q.gens)
  rw [mul_inv_rev, ← mul_assoc, M.v.D.fix_eq]
  exact Sift.residual_inside _ _ _ hg

theorem complete (xs : List M.v.X) (hg : g * q.acc⁻¹ ∈ listGroup q.gens) :
    g * (q.walk g xs).acc⁻¹ ∈ listGroup q.gens ∧
      ∀ x ∈ xs, M.v.D.ρ.act x (g * (q.walk g xs).acc⁻¹) = x := by
  induction xs generalizing q with
  | nil => exact ⟨hg, by simp⟩
  | cons x xs ih =>
    obtain ⟨h,hfix⟩ := ih (q.next g x) (q.next_inside g x hg)
    change _ ∈ listGroup (M.v.D.fix x q.gens) at h
    rw [M.v.D.fix_eq] at h
    exact ⟨h.1, List.forall_mem_cons.mpr ⟨h.2,hfix⟩⟩

theorem exact_acc (hg : g * q.acc⁻¹ ∈ listGroup q.gens) :
    (q.block g M.v.D.points.length).acc = g := by
  rw [block,List.take_length]
  obtain ⟨h,hfix⟩ := q.complete g M.v.D.points hg
  exact (mul_inv_eq_one.mp
    (Sift.isBase_of_faithful _ M.v.D.faithful _ M.v.D.covers _ _ h hfix)).symm

theorem step (i : Fin M.v.D.points.length) :
    q.block g (i.val+1) = (q.block g i.val).next g (M.v.D.points.get i) := by
  rw [block, List.take_succ_eq_append_getElem i.isLt, walk, List.foldl_append]
  rfl

theorem walk_bound (xs : List M.v.X) (b : ℕ) (hb : M.v.n * M.v.n ≤ b)
    (h : q.gens.length ≤ b) : (q.walk g xs).gens.length ≤ b := by
  induction xs generalizing q with
  | nil => exact h
  | cons x xs ih =>
    apply ih (q.next g x)
    exact (M.v.D.reduce_bound _).trans (by rw [M.v.size,pow_two]; exact hb)

theorem index (M : Model) (i : Fin M.v.D.points.length) :
    (M.v.e (M.v.D.points.get i)).val = i.val := by
  have h := congrArg (fun l => l[i.val]?) M.v.order
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem
    (by rw [List.length_finRange, ← M.v.size, ← M.v.D.length]; exact i.isLt),
    List.getElem_finRange] at h
  exact congrArg Fin.val (Option.some.inj h)

end Cursor

end GI.RAM.Quartic.Evaluate
