module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Orbit

@[expose] public section

/-!
# Recovering one lift by a projected stabilizer chain

The state retains only the current lifted generators and one lifted
accumulator. Projecting the state commutes with each step of the
faithful computation, so equality is needed only after projection.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

abbrev Model.plain (M : Model) : Evaluate.Model where
  v := M.v
  tag _ := []
  cap := 0
  bound _ := le_rfl

structure Cursor (M : Model) where
  gens : List M.E
  acc : M.E

namespace Cursor

variable {M : Model} (q : Cursor M) (g : M.v.G)

def project : Evaluate.Cursor M.plain := ⟨M.project q.gens,M.down q.acc⟩

def rep (x : M.v.X) :=
  M.rep (M.orbit q.gens x) x (g * (M.down q.acc)⁻¹)

def next (x : M.v.X) : Cursor M :=
  ⟨M.fix q.gens x,q.rep g x * q.acc⟩

def walk (xs : List M.v.X) := xs.foldl (fun c x => next c g x) q

def block (i : ℕ) := q.walk g (M.v.D.points.take i)

theorem next_eq (x : M.v.X) : (q.next g x).project = q.project.next g x := by
  have e : M.down (q.rep g x) = q.project.rep g x := by
    rw [rep,M.rep_eq _ x (M.one q.gens x),M.orbit_eq]
    rfl
  unfold project next
  simp only [M.fix_eq,map_mul,e]
  rfl

theorem walk_eq (xs : List M.v.X) : (q.walk g xs).project = q.project.walk g xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    change ((q.next g x).walk g xs).project = (q.project.next g x).walk g xs
    rw [ih,q.next_eq]

theorem step (i : Fin M.v.D.points.length) :
    q.block g (i.val+1) = (q.block g i.val).next g (M.v.D.points.get i) := by
  rw [block,List.take_succ_eq_append_getElem i.isLt,walk,List.foldl_append]
  rfl

theorem length (xs : List M.v.X) (b : ℕ) (hb : M.v.n * M.v.n ≤ b)
    (h : q.gens.length ≤ b) : (q.walk g xs).gens.length ≤ b := by
  have hq : q.project.gens.length ≤ b := by rw [project,Model.project,List.length_map]; exact h
  have a := q.project.walk_bound g xs b hb hq
  rw [← q.walk_eq,project,Model.project,List.length_map] at a
  exact a

end Cursor

namespace Model

variable (M : Model) (s : List M.E) (g : M.v.G)

def lift : M.E := ((Cursor.mk (M := M) s 1).block g M.v.D.points.length).acc

theorem lift_eq (hg : g ∈ listGroup (M.project s)) : M.down (M.lift s g) = g := by
  let q := Cursor.mk (M := M) s 1
  have h : g * q.project.acc⁻¹ ∈ listGroup q.project.gens := by
    simpa only [q,Cursor.project,map_one,inv_one,mul_one] using hg
  have a := q.project.exact_acc g h
  rw [Evaluate.Cursor.block,← q.walk_eq] at a
  exact a

end Model
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
