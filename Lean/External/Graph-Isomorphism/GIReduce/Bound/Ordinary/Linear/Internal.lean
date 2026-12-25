module

public import GIReduce.Bound.Ordinary.Linear.Attempt

@[expose] public section

/-!
# Solvable ordinary groups on arbitrary permutation covers

This exit uses no relative intersection request. The normal chain,
the tests at its endpoint and the return through all affine layers
are charged against the original encoded length. Solvability of the
denoted group suffices, even if its permutation cover is nonsolvable.
-/

namespace GI.Faithful.Internal

open GI.Bound GI.Faithful.Layer

variable {d : ℕ} (j : Internal d) (hd : 5 ≤ d)

def linearUnits :=
  let n := (j.single hd).measure
  n + (n^4+1)

theorem linearUnits_bound : j.linearUnits hd ≤ (j.single hd).measure^6 := by
  let n := (j.single hd).measure
  have hn : 2 ≤ n := (by decide : 2 ≤ 16).trans (j.single hd).min_measure
  apply GI.Tables.Size.plus hn (GI.Tables.Size.one (le_refl n))
    (GI.Tables.Size.plus hn (le_refl (n^4)) (GI.Tables.Size.one (by omega : 1 ≤ n)))

def tryLinear (e : ℕ) : Option j.Reply × ℕ :=
  let t := j.single hd
  let p := t.runLinear t.measure e
  (p.1.map (j.recoverSingle hd),j.linearUnits hd * t.measure^e + p.2)

def linearPrice (e : ℕ) : Monomial :=
  ((Monomial.mk 0 (6+e)).plus (Layer.charge (TopQuestion.actionRate e))).substitute ⟨0,13⟩

theorem tryLinear_price (e : ℕ) :
    (j.tryLinear hd e).2 ≤ (linearPrice e).eval (Scales.mk d).F j.measure := by
  let t := j.single hd
  rw [linearPrice,Monomial.substitute_eval,
    show (Monomial.mk 0 13).eval (Scales.mk d).F j.measure = j.measure^13 by simp [Monomial.eval]]
  apply le_trans _ (Monomial.mono_size _ _ (j.single_size hd))
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans t.min_measure))
  apply Nat.add_le_add _ (t.runLinear_bound le_rfl e)
  rw [Monomial.eval,pow_zero,one_mul,pow_add]
  exact Nat.mul_le_mul_right _ (j.linearUnits_bound hd)

theorem tryLinear_good {e : ℕ} {a : j.Reply} (h : (j.tryLinear hd e).1 = some a) :
    j.Good a := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  exact j.recoverSingle_good hd z ((j.single hd).runLinear_good e hz).1

def Obstructed := (j.single hd).Blocked (j.single hd).measure

theorem obstructed {e : ℕ} (h : (j.tryLinear hd e).1 = none) : j.Obstructed hd :=
  (j.single hd).blocked e (Option.map_eq_none_iff.mp h)

theorem Obstructed.nonsolvable {j : Internal d} {hd : 5 ≤ d} (h : j.Obstructed hd) :
    ¬ Group.IsSolvable j.cover.denote :=
  TopQuestion.Blocked.nonsolvable h le_rfl

def solveSolvable (e : ℕ) (h : Group.IsSolvable j.cover.denote) : j.Reply × ℕ :=
  let p := j.tryLinear hd e
  match he : p.1 with
  | some z => (z,p.2)
  | none => False.elim ((j.obstructed hd he).nonsolvable h)

theorem solvable (e : ℕ) (h : Group.IsSolvable j.cover.denote) :
    j.Good (j.solveSolvable hd e h).1 ∧
      (j.solveSolvable hd e h).2 ≤ (linearPrice e).eval (Scales.mk d).F j.measure := by
  dsimp only [solveSolvable]
  split
  · rename_i he
    exact ⟨j.tryLinear_good hd he,j.tryLinear_price hd e⟩
  · rename_i he
    exact False.elim ((j.obstructed hd he).nonsolvable h)

end GI.Faithful.Internal
