module

public import GIReduce.Vector.Weights.Rows

@[expose] public section

/-!
# Project a weighted state and pay for the step

Only the row affects the set of retained positions and the lifted
subgroup. The selected pair, test and coefficient basis can be arbitrary.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

abbrev cost := fee W.s z.level z.seed.card
abbrev available := payment * mass (z.N.width W.e) W.s

theorem pay_row (i : z.p.Index) :
    payment * mass (fun x : z.N.A.kept (z.p.atRow i) => z.N.width W.e x.val) W.s +
      z.cost ≤ z.available := by
  obtain ⟨J,_,hi,hc,he,_⟩ := z.parts (z.p.atRow_mem i)
  have hd : Disjoint (z.N.A.kept (z.p.atRow i)) J :=
    Disjoint.mono_right hi (z.N.A.kept_disjoint _).symm
  have halt : z.goal ≤ J.card ∨ z.active ⊆ J := by
    have hm := z.seed_spec.1
    rw [← he] at hm
    rcases le_total z.goal z.active.card with h|h
    · exact Or.inl ((min_eq_left h).ge.trans hm)
    · exact Or.inr (Finset.eq_of_subset_of_card_le hc ((min_eq_right h).ge.trans hm)).ge
  have h := mass_decrease (z.N.width W.e) W.s _ J (le_trans (by decide) W.hd)
    z.level_spec.1 z.level_bound hd hc (z.seed_pos i) halt
  rw [he] at h
  exact h

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
variable (i : z.p.Index) (q : z.N.Vector z.p i) (h : z.N.Valid z.p i q)
  (a : z.N.Coefficients z.p i q)

noncomputable def descend : State.{u} G P F W where
  N := z.N.child z.p i q h a
  T := z.N.below z.T z.p i q h a
  size := (z.N.decreases z.roster i).le.trans z.size
  widths := z.N.widths_child _ z.widths z.p i q h a

theorem smaller : (z.descend i q h a).N.degree < z.N.degree :=
  z.N.decreases z.roster i

theorem pay_child : (z.descend i q h a).available + z.cost ≤ z.available :=
  z.pay_row i

theorem orbit_child :
    volume (Subset.action z.N.positions) ⊤ z.seed * W.A.potential (z.descend i q h a).T.group ≤
      (W.D+1) * (debit W.s.d z.goal z.active.card * 2^(z.p.atRow i).card) *
        W.A.potential z.T.group := by
  obtain ⟨J,hm,hi,_⟩ := z.parts (z.p.atRow_mem i)
  exact z.T.charge W.A z.active z.goal z.goal_pos z.active_stable hm hi
    (z.N.rowGroup z.p i) (z.N.A.stable_row z.N.η z.p i)

end State
end GI.Position.Batches.Mixed.Vector
