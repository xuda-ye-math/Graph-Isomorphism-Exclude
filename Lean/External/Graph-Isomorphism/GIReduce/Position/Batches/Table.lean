module

public import GITheory.Position.Batches.Rows
public import GITheory.Position.Batches.Compatible
public import GIReduce.Position.Batches.Answer
public import GIReduce.Table.Orbit.Combine

@[expose] public section

/-!
# Feeding saved entry answers to the table reduction

A distinct list of invariant batches numbers the table. Its row action
and every orbit action factor through the position image. Exact entry
records suffice to apply the ordinary orbit and intersection routines.
Their output is the full relaxed answer consumed by restoration.
-/

namespace GI.Position.Batches.Family

open Tables GI.FiniteAlgebra.Transport

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X L : Type} [Group G] [Group L] [DecidableEq X]
  {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
  (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H)
  (p : Roster ((subsets w).comap η)) (hp : ∀ B, B ∈ p.points ↔ B ∈ A.batches)
  (c : p.Index → p.Index → Answer L)
  (hc : ∀ i j, answers (c i j) = A.cell x y E η (p.atRow i) (p.atRow j))

include hc in
theorem numbered_cells : entries c = p.restrict (A.cell x y E η) :=
  funext fun i => funext fun j => hc i j

def table : Tables.Input L where
  rows := p.points.length
  action := p.action
  cell := c
  compatible := by
    rw [numbered_cells A x y E η p c hc]
    exact p.compatible (A.compatible x y E η)

include hp in
theorem table_solutions :
    (A.table x y E η p c hc).solutions = A.relaxed x y E η := by
  change Matches p.action (entries c) = _
  rw [numbered_cells A x y E η p c hc]
  ext g
  rw [p.restrict_iff]
  exact forall_congr' fun B => imp_congr_left (hp B)

variable {d s : ℕ} (R : Faithful.Numbered d s L)

theorem orbit_position (i : p.Index) :
    ∃ σ : RightAction (positionImage w η).range (Fin ((A.table x y E η p c hc).orbit R i).rows),
      σ.comap (positionImage w η).rangeRestrict =
        ((A.table x y E η p c hc).orbit R i).action := by
  let q := Roster.orbit p.action R.gens R.generated i
  refine ⟨(positionOrbit p q).action, RightAction.ext ?_⟩
  exact funext fun j => funext fun g => positionOrbit_act p q j g

include hp in
theorem orbit_intersection (solve : p.Index → Answer L)
    (hs : ∀ i, answers (solve i) = ((A.table x y E η p c hc).orbit R i).solutions)
    (q : Answer L) (hq : ∀ g, g ∈ answers q ↔ ∀ i, g ∈ answers (solve i)) :
    answers q = A.relaxed x y E η := by
  rw [← table_solutions A x y E η p hp c hc]
  ext g
  rw [hq, ← Tables.Input.all_orbits R]
  exact forall_congr' fun i => by rw [hs]

include hp in
theorem combined_answer {r : Tables.Rates} (hd : 1 ≤ d)
    (calls : Orbit.Family r R (A.table x y E η p c hc))
    (f : ∀ q : r.Request R (A.table x y E η p c hc), q.val.Reply)
    (hs : Orbit.Correct calls f) (hv : Orbit.Valid f (Orbit.combine hd calls)) :
    answers ((Orbit.combine hd calls).run f) = A.relaxed x y E η :=
  (Orbit.correct hd calls f hs hv).1.trans (A.table_solutions x y E η p hp c hc)

end GI.Position.Batches.Family
