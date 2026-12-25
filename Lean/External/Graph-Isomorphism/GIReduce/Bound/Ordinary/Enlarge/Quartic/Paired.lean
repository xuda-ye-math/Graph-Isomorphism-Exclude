module

public import GIReduce.Bound.Height.Joined.Quartic.Rate
public import GIReduce.Bound.Height.Paired.Tariff

@[expose] public section

/-!
# A single matching panel fits the late comparison reserve

The late comparison includes a final paired test even when no main
cut is performed. Its price covers one panel on the same frame. Both
the copied ordinary frame and an orbit chart use this domain bound.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {t : Raised.Plan}

private theorem plus_left {T N : ℕ} (hp : 0 < T) (hn : 2 ≤ N) (a b : Monomial) :
    a.eval T N ≤ (a.plus b).eval T N :=
  (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hp hn)

private theorem plus_right {T N : ℕ} (hp : 0 < T) (hn : 2 ≤ N) (a b : Monomial) :
    b.eval T N ≤ (a.plus b).eval T N :=
  (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp hn)

theorem paired (h : Raised.Late.Available t (lateTable t) j) :
    Raised.Late.Fits j (Paired.tariff t.a (OrbitSolver.domain t) t.depth t.rates) t.other := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  have hp := (Scales.mk d).P_pos
  apply Raised.Late.Fits.trans _ h
  refine ⟨RulesWithin.trans ?_ (Raised.Late.comparison t (lateTable t) j),?_,?_⟩
  · exact ⟨plus_left hp h2 _ _,le_rfl,le_rfl,le_rfl⟩
  · apply le_trans _ (plus_left hf h2 _ _)
    apply le_trans _ (plus_right hf h2 _ _)
    apply le_trans _ (plus_right hf h2 _ _)
    exact plus_left hf h2 _ _
  · apply le_trans _ (plus_left hp h2 _ _)
    apply le_trans _ (plus_right hp h2 _ _)
    exact plus_left hp h2 _ _

end GI.Faithful.Ordinary.Frame.Quartic
