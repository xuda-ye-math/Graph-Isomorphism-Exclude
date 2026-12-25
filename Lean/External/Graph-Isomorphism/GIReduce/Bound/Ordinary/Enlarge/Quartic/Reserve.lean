module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Decision

@[expose] public section

/-!
# Uniform prices for homogeneous tests and terminal requests

Choose the path bound first. This permits substitution of the vector
cover size into one fixed price for finding a restriction and another
for computing its block action. The terminal allowance is kept intact,
including the old request count, bit and index restrictions.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.Reserve

open GI.Bound

variable {d : ℕ}

def size (t : Raised.Plan) := (Monomial.mk 0 39).substitute (OrbitSolver.domain t)

theorem size_eval (t : Raised.Plan) (j : Internal d) :
    (size t).eval (Scales.mk d).P j.measure = vectorSize t j := by
  rw [size,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  rfl

theorem substitute (hd : 5 ≤ d) (t : Raised.Plan) (j : Internal d) (a : Monomial) :
    a.eval (GI.Quartic.workScale d) (vectorSize t j) ≤
      (a.substitute (size t).asWork).eval (GI.Quartic.workScale d) j.measure := by
  rw [Monomial.substitute_eval,← size_eval]
  exact a.mono_size _ (((size t).work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _).trans (GI.Quartic.old_eval_le hd _ _))

def testCost (t : Raised.Plan) (find : Monomial) :=
  (find.plus ⟨0,96⟩).substitute (size t).asWork

theorem test_bound (hd : 5 ≤ d) (t : Raised.Plan) (j : Internal d)
    (find : Monomial) (hn : 2 ≤ vectorSize t j) :
    find.eval (GI.Quartic.workScale d) (vectorSize t j) + (vectorSize t j)^96 ≤
      (testCost t find).eval (GI.Quartic.workScale d) j.measure := by
  apply le_trans _ (substitute hd t j (find.plus ⟨0,96⟩))
  have h := Monomial.plus_eval find ⟨0,96⟩ (GI.Quartic.work_pos d) hn
  simpa only [Monomial.eval,pow_zero,one_mul] using h

def extra (t : Raised.Plan) (find : Monomial) (q : Rules) : Rules :=
  {q with prices := {q.prices with work := q.prices.work.plus (testCost t find)}}

noncomputable def fund (t : Raised.Plan) (find : Monomial) (q : Rules) : Raised.Plan :=
  {t with other := t.other.pool (extra (Coverage.prepare t) find q)}

/-- All comparisons here are uniform in the eventual input frame. -/
structure Grants (t : Raised.Plan) (find : Monomial) (q : Rules) (j : Internal d) : Prop where
  permitted : Raised.Late.Fits j q t.other
  terminal : localWork q j ≤ localWork t.other j
  test : (testCost t find).eval (GI.Quartic.workScale d) j.measure ≤ localWork t.other j

theorem supply (t : Raised.Plan) (find : Monomial) (q table top : Rules) (j : Internal d) :
    Grants (Coverage.plan (fund t find q) table top) find q j := by
  let b := extra (Coverage.prepare t) find q
  let r := Coverage.plan (fund t find q) table top
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := GI.Quartic.work_pos d
  have old : Raised.Late.Fits j q b :=
    ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,
      (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos h2),le_rfl⟩
  have inside : Raised.Late.Fits j b r.other :=
    (Raised.Late.Fits.right j t.other b).trans
      (Coverage.retained (Coverage.prepare (fund t find q)) table top j)
  have hw : localWork b j ≤ localWork r.other j := by
    apply le_trans _ ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))
    exact (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hf h2)
  refine ⟨old.trans inside,?_,?_⟩
  · exact ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2)).trans hw
  · exact ((Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hf h2)).trans hw

end GI.Faithful.Ordinary.Frame.Quartic.Reserve
